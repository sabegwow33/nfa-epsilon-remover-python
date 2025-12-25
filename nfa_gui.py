import tkinter as tk
from tkinter import messagebox, filedialog
from tkinter import ttk
import math

# ==========================================
# Core NFA Logic
# ==========================================

class NFA:
    def __init__(self, states, alphabet, transitions, initial_state, final_states):
        self.states = states
        self.alphabet = alphabet
        self.transitions = transitions
        self.initial_state = initial_state
        self.final_states = final_states

def compute_epsilon_closure(nfa):
    """
    Compute the ε-closure for every state in the NFA.

    Theory: ε-closure(q) is the set of states reachable from q by taking
    zero or more ε-transitions. This is computed by a DFS/BFS from each
    state following only ε-edges.
    """
    epsilon_closures = {}
    for state in nfa.states:
        stack = [state]
        closure = {state}
        while stack:
            current = stack.pop()
            if current in nfa.transitions and 'ε' in nfa.transitions[current]:
                for next_state in nfa.transitions[current]['ε']:
                    if next_state not in closure:
                        closure.add(next_state)
                        stack.append(next_state)
        epsilon_closures[state] = closure
    return epsilon_closures

def compute_new_transitions(nfa, epsilon_closures):
    """
    Build the ε-free transition function δ' for the equivalent NFA.

    Formal formula used:
        δ'(q, a) = ε-closure( ⋃_{p ∈ ε-closure(q)} δ(p, a) )

    Explanation:
    - For each state q and input symbol a (a != ε), gather all target
      states reachable from any p in ε-closure(q) by an a-transition.
    - Then take the ε-closure of that union to include states reachable
      after consuming a and any subsequent ε-moves.
    """
    new_transitions = {}
    for state in nfa.states:
        new_transitions[state] = {}
        for symbol in nfa.alphabet:  # nfa.alphabet is expected to NOT contain ε
            reachable_via_symbol = set()
            closure_of_state = epsilon_closures[state]
            symbol_targets = set()
            for p in closure_of_state:
                if p in nfa.transitions and symbol in nfa.transitions[p]:
                    symbol_targets.update(nfa.transitions[p][symbol])
            # After taking the 'symbol' transition, include ε-closures of those targets
            for t in symbol_targets:
                reachable_via_symbol.update(epsilon_closures[t])
            if reachable_via_symbol:
                new_transitions[state][symbol] = reachable_via_symbol
    return new_transitions

def compute_new_final_states(nfa, epsilon_closures):
    """
    A state q is final in the ε-free NFA if its ε-closure contains
    at least one original final state.

    Formally:
        F' = { q ∈ Q | ε-closure(q) ∩ F ≠ ∅ }
    """
    new_final_states = set()
    for state in nfa.states:
        if not epsilon_closures[state].isdisjoint(nfa.final_states):
            new_final_states.add(state)
    return new_final_states

# ==========================================
# Visualization Logic (Canvas Drawing)
# ==========================================

class AutomatonVisualizer(tk.Canvas):
    def __init__(self, master, width=600, height=400, bg_color="#263238", **kwargs):
        # Dark / low-eye-strain default palette for comfortable viewing
        super().__init__(master, width=width, height=height, bg=bg_color, highlightthickness=0, **kwargs)
        self.width = width
        self.height = height
        self.node_radius = 22
        # Dark-theme colors (muted, high-contrast text)
        self.col_state_fill = "#37474f"     # muted slate for node fill
        self.col_state_outline = "#80cbc4"  # soft teal outline
        self.col_start_fill = "#2e3b36"     # slightly different start node fill
        self.col_start_outline = "#4db6ac"  # start outline (teal)
        self.col_final_outline = "#ff8a80"  # soft red for final-state ring
        self.col_edge = "#b0bec5"           # light grey edges
        self.col_text = "#eceff1"           # very light text for labels
        # Label background / text for edge labels (configurable for themes)
        self.label_bg = "#fff9c4"
        self.label_text_color = "#c62828"
        self._canvas_bg = bg_color

    def draw_nfa(self, nfa):
        self.delete("all")  # Clear canvas
        
        states = sorted(list(nfa.states))
        num_states = len(states)
        if num_states == 0:
            return

        # Calculate positions
        w = self.winfo_width()
        h = self.winfo_height()
        if w < 50: w = int(self['width'])
        if h < 50: h = int(self['height'])
        
        center_x, center_y = w / 2, h / 2
        radius = min(center_x, center_y) - 70
        if radius < 50: radius = 100
        
        positions = {}
        angle_step = 2 * math.pi / num_states
        
        for i, state in enumerate(states):
            angle = i * angle_step - math.pi / 2
            x = center_x + radius * math.cos(angle)
            y = center_y + radius * math.sin(angle)
            positions[state] = (x, y)
        # Expose positions so external code can interact with nodes
        self.node_positions = positions
        self.node_items = {}

        # Collect Edge Instructions
        # We process them but delay drawing to manage Z-order
        # Layers: 0=Lines, 1=Nodes, 2=Labels
        edge_lines = []
        edge_labels = []
        
        edges = {}
        def add_edge_data(u, v, label):
            key = (u, v)
            if key not in edges: edges[key] = []
            edges[key].append(label)

        for u, trans in nfa.transitions.items():
            for symbol, targets in trans.items():
                for v in targets:
                    add_edge_data(u, v, symbol)

        for (u, v), labels in edges.items():
            label_text = ",".join(sorted(labels))
            if u not in positions or v not in positions: continue
            x1, y1 = positions[u]
            x2, y2 = positions[v]
            
            # Prepare data for drawing
            if u == v:
                edge_lines.append(('loop', x1, y1, label_text))
            else:
                curved = (v, u) in edges
                edge_lines.append(('direct', x1, y1, x2, y2, label_text, curved))

        # --- DRAW LAYER 1: Lines ---
        for item in edge_lines:
            if item[0] == 'loop':
                _, x, y, label = item
                self._draw_loop_line(x, y)
            else:
                _, x1, y1, x2, y2, label, curved = item
                self._draw_direct_line(x1, y1, x2, y2, curved)

        # --- DRAW LAYER 2: Nodes ---
        for state in states:
            x, y = positions[state]
            r = self.node_radius
            
            fill_col = self.col_state_fill
            outline_col = self.col_state_outline
            width = 2
            
            if state == nfa.initial_state:
                fill_col = self.col_start_fill
                outline_col = self.col_start_outline
            
            # State circle (add tags so we can bind clicks to nodes)
            oval_id = self.create_oval(x-r, y-r, x+r, y+r, fill=fill_col, outline=outline_col, width=width, tags=("node", f"node:{state}"))
            
            if state in nfa.final_states:
                self.create_oval(x-r+4, y-r+4, x+r-4, y+r-4, outline=self.col_final_outline, width=2, tags=("node", f"node:{state}"))

            text_id = self.create_text(x, y, text=state, font=("Segoe UI", 10, "bold"), fill=self.col_text, tags=("node", f"node:{state}"))
            # Record item ids for possible future highlight
            self.node_items[state] = (oval_id, text_id)
            
            if state == nfa.initial_state:
                self.create_line(x-r-30, y, x-r, y, arrow=tk.LAST, width=2, fill=self.col_edge)

        # --- DRAW LAYER 3: Labels (Top Most) ---
        # We recalculate positions slightly or reuse stored ones
        for item in edge_lines:
            if item[0] == 'loop':
                _, x, y, label = item
                self._draw_loop_label(x, y, label)
            else:
                _, x1, y1, x2, y2, label, curved = item
                self._draw_direct_label(x1, y1, x2, y2, label, curved)

    # --- Low Level Draw Helpers ---
    def _draw_loop_line(self, x, y):
        r = self.node_radius
        x1, y1 = x - r/2, y - r*0.8
        x2, y2 = x + r/2, y - r*0.8
        c1x, c1y = x - r*2, y - r*3
        c2x, c2y = x + r*2, y - r*3
        self.create_line(x1, y1, c1x, c1y, c2x, c2y, x2, y2, smooth=True, arrow=tk.LAST, width=1.5, fill=self.col_edge)

    def _draw_loop_label(self, x, y, label):
        r = self.node_radius
        self.draw_label(x, y - r*3.4, label)

    def _draw_direct_line(self, x1, y1, x2, y2, curved):
        dx = x2 - x1
        dy = y2 - y1
        dist = math.hypot(dx, dy)
        if dist == 0: return

        ux, uy = dx/dist, dy/dist
        start_x = x1 + ux * self.node_radius
        start_y = y1 + uy * self.node_radius
        end_x = x2 - ux * self.node_radius
        end_y = y2 - uy * self.node_radius

        if curved:
            mid_x = (start_x + end_x) / 2
            mid_y = (start_y + end_y) / 2
            offset_dist = 40
            ctrl_x = mid_x - uy * offset_dist
            ctrl_y = mid_y + ux * offset_dist
            self.create_line(start_x, start_y, ctrl_x, ctrl_y, end_x, end_y, smooth=True, arrow=tk.LAST, width=1.5, fill=self.col_edge)
        else:
            self.create_line(start_x, start_y, end_x, end_y, arrow=tk.LAST, width=1.5, fill=self.col_edge)

    def _draw_direct_label(self, x1, y1, x2, y2, label, curved):
        # Similar logic to find position
        dx = x2 - x1
        dy = y2 - y1
        if dx == 0 and dy == 0: return
        dist = math.hypot(dx, dy)
        ux, uy = dx/dist, dy/dist
        start_x = x1 + ux * self.node_radius
        start_y = y1 + uy * self.node_radius
        end_x = x2 - ux * self.node_radius
        end_y = y2 - uy * self.node_radius

        if curved:
            mid_x = (start_x + end_x) / 2
            mid_y = (start_y + end_y) / 2
            offset_dist = 40
            ctrl_x = mid_x - uy * offset_dist
            ctrl_y = mid_y + ux * offset_dist
            self.draw_label(ctrl_x, ctrl_y, label)
        else:
            mid_x = (start_x + end_x) / 2
            mid_y = (start_y + end_y) / 2
            self.draw_label(mid_x - uy*10, mid_y + ux*10, label)

    def draw_label(self, x, y, text):
        # Draw text with solid background (uses configurable colors for themes)
        t_id = self.create_text(x, y, text=text, fill=self.label_text_color, font=("Segoe UI", 11, "bold"))
        bbox = self.bbox(t_id)
        if bbox:
            # Add padding and use configured background color
            rect_id = self.create_rectangle(bbox[0]-4, bbox[1]-2, bbox[2]+4, bbox[3]+2, fill=self.label_bg, outline="#ffeb3b", width=1)
            self.tag_lower(rect_id, t_id)



# ==========================================
# GUI Application
# ==========================================

class NFAApp:
    def __init__(self, root):
        self.root = root
        self.root.title("NFA ε-Remover Suite")
        self.root.geometry("1200x800")
        self.theme = "dark"   # current theme: 'dark' or 'light'
        
        # Use a calm dark theme for eye comfort
        style = ttk.Style()
        try:
            style.theme_use('clam')  # keep 'clam' for cross-platform look
        except Exception:
            pass

        # Comfortable, low-strain background / foreground colors
        bg_color = "#263238"      # deep slate background
        panel_bg = "#2b3940"      # slightly lighter panel
        accent = "#80cbc4"        # gentle teal accent
        text_fg = "#eceff1"       # light text
        btn_active = "#1f2a2b"

        self.root.configure(bg=bg_color)
        
        # TTK Styling (entries / labels / buttons)
        style.configure("TFrame", background=panel_bg)
        style.configure("TLabel", background=panel_bg, foreground=text_fg, font=("Segoe UI", 11))
        style.configure("TButton", font=("Segoe UI", 11, "bold"), padding=8, background=panel_bg, foreground="#072026")
        style.configure("Header.TLabel", font=("Segoe UI", 16, "bold"), foreground=accent, background=panel_bg)
        style.configure("Group.TLabelframe", background=panel_bg)
        style.configure("Group.TLabelframe.Label", background=panel_bg, font=("Segoe UI", 11, "bold"), foreground=accent)
        # Entry field background + foreground for better contrast
        style.configure("TEntry", fieldbackground="#37474f", foreground=text_fg)
        style.map("TButton", background=[("active", btn_active)], foreground=[("active", "#ffffff")])

        # --- Main Layout ---
        sidebar = ttk.Frame(root, width=360, padding=18, style="TFrame")
        sidebar.pack(side=tk.LEFT, fill=tk.Y)
        sidebar.pack_propagate(False)
        self.sidebar = sidebar

        content = ttk.Frame(root, padding=12, style="TFrame")
        content.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True)

        # Credits / authors (top-left)
        credits_top = ttk.Label(sidebar, text="Made by: Kellil Yasser A.moumen | Beggour Mohamed Wajih\nSec Speciality Group 2", style="TLabel", wraplength=320)
        credits_top.pack(anchor="w", pady=(0,8))

        # Sidebar Content
        ttk.Label(sidebar, text="Configuration", style="Header.TLabel").pack(anchor="w", pady=(0, 18))

        self.input_group = ttk.LabelFrame(sidebar, text="NFA Definition", style="Group.TLabelframe", padding=12)
        self.input_group.pack(fill="x", pady=6)

        self._add_field(self.input_group, "States (Q):", "q0,q1,q2", "states_entry")
        self._add_field(self.input_group, "Alphabet (Σ):", "a,b", "alphabet_entry")
        self._add_field(self.input_group, "Start State (q0):", "q0", "initial_entry")
        self._add_field(self.input_group, "Final States (F):", "q2", "final_entry")

        # Per-section header toggles: small arrows to collapse/expand each group
        self.input_header = ttk.Frame(self.input_group)
        self.input_header.pack(fill='x')
        self.input_toggle_btn = ttk.Button(self.input_header, text='▾', width=2, command=self.toggle_input_group, style="TButton")
        self.input_toggle_btn.pack(side=tk.RIGHT, padx=(0,4), pady=(0,2))

        # (Transitions header toggle will be added inside the transitions group below)

        self.trans_group = ttk.LabelFrame(sidebar, text="Transitions (δ)", style="Group.TLabelframe", padding=12)
        self.trans_group.pack(fill="x", pady=12)

        # Header with small toggle arrow for this section
        self.trans_header = ttk.Frame(self.trans_group)
        self.trans_header.pack(fill='x')
        self.trans_toggle_btn = ttk.Button(self.trans_header, text='▾', width=2, command=self.toggle_trans_group, style="TButton")
        self.trans_toggle_btn.pack(side=tk.RIGHT, padx=(0,4), pady=(0,2))
        
        ttk.Label(self.trans_group, text="Format: src, input, dst", background=panel_bg, foreground=text_fg).pack(anchor="w")
        ttk.Label(self.trans_group, text="(Use 'ε' or 'eps' for epsilon)", font=("Segoe UI", 9), foreground="#b0bec5", background=panel_bg).pack(anchor="w", pady=(0, 6))
        
        # Text widgets: dark bg, light text, monospace font for readability
        self.trans_text = tk.Text(self.trans_group, height=8, width=34, font=("Consolas", 11), relief="flat",
                                  bg="#263238", fg=text_fg, insertbackground=text_fg, borderwidth=1, highlightthickness=1, highlightbackground="#37474f")
        self.trans_text.pack(fill="x")
        self.trans_text.insert("1.0", "q0,eps,q1\nq1,a,q1\nq1,eps,q2\nq2,b,q0")

        # compact summary labels (created but hidden until needed)
        self.input_summary_label = ttk.Label(self.input_group, text="", style="TLabel", wraplength=320, cursor="hand2")
        self.trans_summary_label = ttk.Label(self.trans_group, text="", style="TLabel", wraplength=320, cursor="hand2")
        # clicking the summaries toggles the corresponding group
        self.input_summary_label.bind("<Button-1>", lambda e: self.toggle_input_group())
        self.trans_summary_label.bind("<Button-1>", lambda e: self.toggle_trans_group())

        # live-update summaries when user edits fields
        try:
            self.states_entry.bind("<KeyRelease>", lambda e: self._update_compact_summaries())
            self.alphabet_entry.bind("<KeyRelease>", lambda e: self._update_compact_summaries())
            self.initial_entry.bind("<KeyRelease>", lambda e: self._update_compact_summaries())
            self.final_entry.bind("<KeyRelease>", lambda e: self._update_compact_summaries())
            self.trans_text.bind("<KeyRelease>", lambda e: self._update_compact_summaries())
        except Exception:
            pass

        # state to store children pack info for restore (used when collapsing per-section)
        self._input_children_info = None
        self._trans_children_info = None

        self.convert_btn = ttk.Button(sidebar, text="▶ Process & Visualize", command=self.process, style="TButton")
        self.convert_btn.pack(fill="x", pady=8)

        # Theme toggle button (light / dark)
        self.theme_btn = ttk.Button(sidebar, text="Switch to Light Theme", command=self.toggle_theme, style="TButton")
        self.theme_btn.pack(fill="x", pady=(0, 12))

        log_group = ttk.LabelFrame(sidebar, text="Results Log", style="Group.TLabelframe", padding=10)
        log_group.pack(fill="both", expand=True)

        # Create a frame so we can attach both vertical and horizontal scrollbars
        log_frame = ttk.Frame(log_group)
        log_frame.pack(fill="both", expand=True)

        # Use no wrap so users on small screens can scroll horizontally to inspect tables
        self.log_text = tk.Text(log_frame, state="disabled", font=("Consolas", 10), relief="flat",
                    bg="#263238", fg=text_fg, insertbackground=text_fg, wrap="none")
        self.log_text.grid(row=0, column=0, sticky="nsew")

        v_scroll = ttk.Scrollbar(log_frame, orient=tk.VERTICAL, command=self.log_text.yview)
        v_scroll.grid(row=0, column=1, sticky="ns")
        h_scroll = ttk.Scrollbar(log_frame, orient=tk.HORIZONTAL, command=self.log_text.xview)
        h_scroll.grid(row=1, column=0, sticky="ew")

        self.log_text["yscrollcommand"] = v_scroll.set
        self.log_text["xscrollcommand"] = h_scroll.set

        log_frame.rowconfigure(0, weight=1)
        log_frame.columnconfigure(0, weight=1)

        # Buttons: Open popup log (resizable), Save log, and Font size control
        btns_frame = ttk.Frame(log_group)
        btns_frame.pack(fill="x", pady=(6, 0))

        self.open_log_btn = ttk.Button(btns_frame, text="Open Log Window", command=self.open_log_window, style="TButton")
        self.open_log_btn.pack(side=tk.LEFT, padx=(0, 6))

        self.save_log_btn = ttk.Button(btns_frame, text="Save Log...", command=self.save_log_to_file, style="TButton")
        self.save_log_btn.pack(side=tk.LEFT, padx=(0, 6))

        # Log font size control for readability on small screens
        self.log_font_size = tk.IntVar(value=10)
        self.log_font_scale = tk.Scale(btns_frame, from_=8, to=20, orient=tk.HORIZONTAL, length=120,
                           label="Font", command=self.set_log_font_size)
        self.log_font_scale.set(10)
        self.log_font_scale.pack(side=tk.RIGHT)

        # --- Main Content (Graphs) ---
        graph_pane = ttk.PanedWindow(content, orient=tk.HORIZONTAL)
        graph_pane.pack(fill=tk.BOTH, expand=True)
        self.graph_pane = graph_pane

        frame_orig = ttk.LabelFrame(graph_pane, text="Original NFA (With ε)", style="Group.TLabelframe", padding=8)
        graph_pane.add(frame_orig, weight=1)
        
        # Pass darker bg to canvases for consistent theme
        self.canvas_orig = AutomatonVisualizer(frame_orig, bg_color="#263238")
        self.canvas_orig.pack(fill=tk.BOTH, expand=True)

        frame_res = ttk.LabelFrame(graph_pane, text="Equivalent NFA (No ε)", style="Group.TLabelframe", padding=8)
        graph_pane.add(frame_res, weight=1)

        self.canvas_res = AutomatonVisualizer(frame_res, bg_color="#263238")
        self.canvas_res.pack(fill=tk.BOTH, expand=True)

        # Hold last processed NFAs so theme toggle can redraw them
        self.last_original_nfa = None
        self.last_result_nfa = None
        # State for interactive linking (click a node, press a letter (or 'e' for epsilon), then click target)
        self.pending_source = None
        self.pending_symbol = None
        self.selection_marker = None

        # Bind key events to capture symbol for linking and canvas node clicks
        self.root.bind("<Key>", self.on_keypress)
        # Bind node clicks on the original canvas; tag 'node' is applied in AutomatonVisualizer
        self.canvas_orig.tag_bind("node", "<Button-1>", self.on_canvas_node_click)

        # Credits / authors
        # Width controls (user-adjustable)
        ttk.Label(sidebar, text="Adjust Layout", style="Header.TLabel").pack(anchor="w", pady=(8,6))
        # Sidebar width scale
        self.sidebar_width_scale = tk.Scale(sidebar, from_=200, to=700, orient=tk.HORIZONTAL, length=300,
                            label="Sidebar Width (px)", command=self.on_sidebar_width_change)
        self.sidebar_width_scale.set(360)
        self.sidebar_width_scale.pack(fill="x", pady=(0,6))

        # Left pane ratio (percentage of graph area allocated to Original NFA)
        self.pane_ratio_scale = tk.Scale(sidebar, from_=20, to=80, orient=tk.HORIZONTAL, length=300,
                         label="Original NFA Width (%)", command=self.on_pane_ratio_change)
        self.pane_ratio_scale.set(50)
        self.pane_ratio_scale.pack(fill="x", pady=(0,6))

        # (Credits already placed at top-left)

        # Start with light theme by toggling once (initial theme is dark in __init__) so UI opens light
        self.toggle_theme()


    def _add_field(self, parent, label, default, attr_name):
        f = ttk.Frame(parent)
        f.pack(fill="x", pady=4)
        ttk.Label(f, text=label, width=15).pack(side=tk.LEFT)
        entry = ttk.Entry(f)
        entry.pack(side=tk.RIGHT, fill="x", expand=True)
        entry.insert(0, default)
        setattr(self, attr_name, entry)

    def log(self, msg):
        self.log_text.config(state="normal")
        self.log_text.insert("end", msg + "\n")
        self.log_text.see("end")
        self.log_text.config(state="disabled")
        # If a detached log window is open, update its content as well
        self._sync_log_window()

    def _sync_log_window(self):
        # Keep popup log window content synchronized for readability on small screens
        if hasattr(self, 'log_window_text') and self.log_window_text:
            try:
                self.log_window_text.config(state="normal")
                self.log_window_text.delete("1.0", "end")
                self.log_window_text.insert("1.0", self.log_text.get("1.0", "end"))
                self.log_window_text.see("end")
                self.log_window_text.config(state="disabled")
            except Exception:
                pass

    def set_log_font_size(self, val):
        try:
            size = int(float(val))
        except Exception:
            size = 10
        self.log_text.configure(font=("Consolas", size))
        if hasattr(self, 'log_window_text') and self.log_window_text:
            self.log_window_text.configure(font=("Consolas", size))

    def open_log_window(self):
        # Open a separate resizable window that shows the full log (handy on small screens)
        if hasattr(self, 'log_window') and self.log_window and tk.Toplevel.winfo_exists(self.log_window):
            try:
                self.log_window.lift()
            except Exception:
                pass
            return
        self.log_window = tk.Toplevel(self.root)
        self.log_window.title("Results Log")
        self.log_window.geometry("800x420")
        # Resizable by default
        self.log_window.rowconfigure(0, weight=1)
        self.log_window.columnconfigure(0, weight=1)

        self.log_window_text = tk.Text(self.log_window, font=("Consolas", self.log_font_size.get()), wrap="none")
        self.log_window_text.grid(row=0, column=0, sticky="nsew")

        v = ttk.Scrollbar(self.log_window, orient=tk.VERTICAL, command=self.log_window_text.yview)
        v.grid(row=0, column=1, sticky="ns")
        h = ttk.Scrollbar(self.log_window, orient=tk.HORIZONTAL, command=self.log_window_text.xview)
        h.grid(row=1, column=0, sticky="ew")
        self.log_window_text['yscrollcommand'] = v.set
        self.log_window_text['xscrollcommand'] = h.set

        # Copy current log content
        try:
            content = self.log_text.get("1.0", "end")
            self.log_window_text.insert("1.0", content)
            self.log_window_text.config(state="disabled")
        except Exception:
            pass

        def _on_close():
            try:
                self.log_window.destroy()
            finally:
                self.log_window = None
                self.log_window_text = None

        self.log_window.protocol("WM_DELETE_WINDOW", _on_close)

    def save_log_to_file(self):
        txt = self.log_text.get("1.0", "end")
        if not txt.strip():
            messagebox.showinfo("Save Log", "Log is empty.")
            return
        path = filedialog.asksaveasfilename(defaultextension=".txt", filetypes=[("Text Files", "*.txt"), ("All Files", "*.*")])
        if not path:
            return
        try:
            with open(path, 'w', encoding='utf-8') as f:
                f.write(txt)
            messagebox.showinfo("Save Log", f"Saved to {path}")
        except Exception as e:
            messagebox.showerror("Save Log", f"Failed to save: {e}")

    def process(self):
        try:
            self.log_text.config(state="normal")
            self.log_text.delete("1.0", "end")
            self.log_text.config(state="disabled")

            # Parse states & alphabet
            states = {s.strip() for s in self.states_entry.get().split(',') if s.strip()}
            raw_alphabet = {s.strip() for s in self.alphabet_entry.get().split(',') if s.strip()}
            initial = self.initial_entry.get().strip()
            final_raw = self.final_entry.get().split(',')
            final = {s.strip() for s in final_raw if s.strip()}

            # Normalize / remove epsilon tokens from the alphabet; we never keep ε in Σ
            eps_tokens = {'ε', 'eps', 'epsilon'}
            cleaned_alphabet = {sym for sym in raw_alphabet if sym and sym.lower() not in eps_tokens and sym != 'ε'}

            # Parse transitions
            raw_trans = self.trans_text.get("1.0", "end").strip().split('\n')
            transitions = {}
            for lineno, line in enumerate(raw_trans, start=1):
                if not line.strip():
                    continue
                parts = line.split(',')
                if len(parts) >= 3:
                    src = parts[0].strip()
                    sym = parts[1].strip()
                    dst = parts[2].strip()
                    # Normalize epsilon token to 'ε'
                    if sym.lower() in ['eps', 'epsilon', 'ε']:
                        sym = 'ε'
                    # Validate referenced states exist
                    if src not in states:
                        self.log(f"Error: transition line {lineno}: source state '{src}' is not declared in Q.")
                        return
                    if dst not in states:
                        self.log(f"Error: transition line {lineno}: destination state '{dst}' is not declared in Q.")
                        return
                    # Validate symbol belongs to alphabet (except ε)
                    if sym != 'ε' and sym not in cleaned_alphabet:
                        self.log(f"Error: transition line {lineno}: symbol '{sym}' not in alphabet Σ.")
                        return
                    if src not in transitions:
                        transitions[src] = {}
                    if sym not in transitions[src]:
                        transitions[src][sym] = set()
                    transitions[src][sym].add(dst)
                else:
                    self.log(f"Warning: skipping malformed transition line {lineno}: '{line}'")

            # Validate start/final states
            if initial and initial not in states:
                self.log(f"Error: Start state '{initial}' not found in Q.")
                return
            bad_finals = [q for q in final if q not in states]
            if bad_finals:
                self.log(f"Error: Final state(s) {bad_finals} not found in Q.")
                return

            # Build original NFA (transitions may contain ε edges; alphabet for algorithm excludes ε)
            original_nfa = NFA(states, cleaned_alphabet, transitions, initial, final)

            # Compute ε-closures
            self.log("Computing ε-closures...")
            closures = compute_epsilon_closure(original_nfa)
            # Improved formatting: use set notation and sorted members for predictability
            for q in sorted(closures.keys()):
                members = ", ".join(sorted(closures[q]))
                self.log(f"ε-closure({q}) = {{{members}}}")

            # Compute new transitions (uses the formal formula δ'(q,a) = ε-closure( ⋃_{p ∈ ε-closure(q)} δ(p,a) ))
            new_trans = compute_new_transitions(original_nfa, closures)

            # Compute new final states: q is final if ε-closure(q) contains any original final state
            new_final = compute_new_final_states(original_nfa, closures)

            # Draw Original (may include ε edges)
            self.canvas_orig.draw_nfa(original_nfa)

            # Ensure ε never appears in the resulting NFA (alphabet cleaned, compute_new_transitions only used these symbols)
            result_nfa = NFA(states, cleaned_alphabet, new_trans, initial, new_final)
            self.canvas_res.draw_nfa(result_nfa)

            # Remember last NFAs for redraws when theme changes
            self.last_original_nfa = original_nfa
            self.last_result_nfa = result_nfa

            # Logging final states: clearly separate original vs inferred finals
            self.log("\n" + "="*30)
            self.log(" FINAL STATES")
            self.log("="*30)
            self.log(f"Original final states F   = {{{', '.join(sorted(final))}}}")
            self.log(f"Equivalent NFA finals F'  = {{{', '.join(sorted(new_final))}}}")
            inferred = new_final - final
            if inferred:
                self.log(f"Inferred additional final states (F' \\ F) = {{{', '.join(sorted(inferred))}}}")
            else:
                self.log("No additional final states inferred (F' \\ F = ∅).")

            # Transition table (no ε)
            self.log("\n" + "="*30)
            self.log(" TRANSITION TABLE (No ε)")
            self.log("="*30)

            header = f"{'State':<10}"
            sorted_alpha = sorted(list(cleaned_alphabet))
            for sym in sorted_alpha:
                header += f"| {sym:<12}"
            self.log(header)
            self.log("-" * len(header))

            for state in sorted(list(states)):
                row = f"{state:<10}"
                for sym in sorted_alpha:
                    if state in new_trans and sym in new_trans[state]:
                        ns = "{" + ",".join(sorted(new_trans[state][sym])) + "}"
                        row += f"| {ns:<12}"
                    else:
                        row += f"| {'-':<12}"
                self.log(row)

            # If sidebar is compact, update the compact summaries
            try:
                self._update_compact_summaries()
            except Exception:
                pass

        except Exception as e:
            # Keep the existing logging mechanism for errors
            self.log(f"Error: {e}")
            print(e)

    # ----------------- Interactive linking handlers -----------------
    def on_canvas_node_click(self, event):
        canvas = event.widget
        try:
            cur = canvas.find_withtag("current")
            if not cur:
                return
            tags = canvas.gettags(cur[0])
            state_tag = next((t for t in tags if t.startswith("node:")), None)
            if not state_tag:
                return
            state = state_tag.split(":", 1)[1]
        except Exception:
            return

        # If no source selected, set this as source
        if not self.pending_source:
            self.pending_source = state
            # highlight
            if hasattr(canvas, 'node_positions') and state in canvas.node_positions:
                x, y = canvas.node_positions[state]
                r = canvas.node_radius
                # remove old marker
                if self.selection_marker:
                    try:
                        canvas.delete(self.selection_marker)
                    except Exception:
                        pass
                self.selection_marker = canvas.create_oval(x-r-6, y-r-6, x+r+6, y+r+6, outline="#ffd54f", width=3, tags=("selection",))
            self.log(f"Source selected: {state}. Now press a letter (or 'e' for ε).")
            return

        # If source already selected
        # If user clicked again on source, toggle off
        if self.pending_source == state and not self.pending_symbol:
            self.clear_selection()
            self.log("Selection cancelled.")
            return

        # If we have a source but no symbol yet, change source to clicked node
        if self.pending_source and not self.pending_symbol:
            # change selection
            self.pending_source = state
            # update highlight
            if hasattr(canvas, 'node_positions') and state in canvas.node_positions:
                x, y = canvas.node_positions[state]
                r = canvas.node_radius
                if self.selection_marker:
                    try:
                        canvas.delete(self.selection_marker)
                    except Exception:
                        pass
                self.selection_marker = canvas.create_oval(x-r-6, y-r-6, x+r+6, y+r+6, outline="#ffd54f", width=3, tags=("selection",))
            self.log(f"Source changed: {state}. Now press a letter (or 'e' for ε).")
            return

        # If we have both source and symbol, create transition from source -> clicked state
        if self.pending_source and self.pending_symbol:
            src = self.pending_source
            dst = state
            sym = self.pending_symbol
            # Normalize epsilon
            if sym.lower() == 'e' or sym == 'ε':
                sym = 'ε'
            # Append to transitions text box
            cur_text = self.trans_text.get("1.0", "end").strip()
            new_line = f"{src},{sym},{dst}"
            if cur_text:
                self.trans_text.insert("end", "\n" + new_line)
            else:
                self.trans_text.insert("end", new_line)
            self.log(f"Added transition: {src},{sym},{dst}")
            # Re-process to refresh visuals and internal state
            self.clear_selection()
            try:
                self.process()
            except Exception as e:
                self.log(f"Error updating NFA after adding transition: {e}")

    def on_keypress(self, event):
        # Only accept single-character letters for symbols; 'e' means epsilon
        if not self.pending_source:
            return
        ch = event.char
        if not ch:
            # allow Escape to cancel
            if event.keysym == 'Escape':
                self.clear_selection()
                self.log("Selection cancelled.")
            return
        ch = ch.strip()
        if not ch:
            return
        # Accept a-z, A-Z, digits, or map 'e' to epsilon
        if len(ch) == 1 and (ch.isalnum() or ch.isalpha()):
            sym = ch
            if sym.lower() == 'e':
                sym = 'ε'
            self.pending_symbol = sym
            self.log(f"Symbol '{sym}' selected. Click target node to create transition from {self.pending_source}.")

    # ----------------- Layout control handlers -----------------
    def on_sidebar_width_change(self, val):
        try:
            w = int(float(val))
            self.sidebar.config(width=w)
        except Exception:
            pass

    def on_pane_ratio_change(self, val):
        try:
            ratio = int(float(val))
            # compute target sash pos based on current graph_pane width
            self.root.update_idletasks()
            total = self.graph_pane.winfo_width()
            if total <= 0:
                return
            pos = int(total * ratio / 100)
            try:
                self.graph_pane.sashpos(0, pos)
            except Exception:
                # fallback: try configuring after a short delay
                self.root.after(50, lambda: self.graph_pane.sashpos(0, pos))
        except Exception:
            pass

    def clear_selection(self):
        # Remove visual selection and reset state
        try:
            if self.selection_marker:
                try:
                    self.canvas_orig.delete(self.selection_marker)
                except Exception:
                    pass
                self.selection_marker = None
        finally:
            self.pending_source = None
            self.pending_symbol = None

    def _update_compact_summaries(self):
        # Update the text used for compact labels
        states = self.states_entry.get()
        alph = self.alphabet_entry.get()
        initial = self.initial_entry.get()
        finals = self.final_entry.get()
        trans = self.trans_text.get("1.0", "end").strip().splitlines()

        inp_summary = f"Q: {states}  |  Σ: {alph}  |  start: {initial}  |  F: {finals}"
        trans_preview = ', '.join(trans[:3])
        if len(trans) > 3:
            trans_preview += f"  ...(+{len(trans)-3} more)"

        try:
            self.input_summary_label.config(text=inp_summary)
            self.trans_summary_label.config(text=f"Transitions: {len(trans)} lines\n{trans_preview}")
        except Exception:
            pass

    def toggle_input_group(self):
        """Toggle (collapse/expand) the NFA Definition group independently."""
        if not getattr(self, 'input_collapsed', False):
            # Collapse: store children's pack info and hide them (except header and summary)
            self._input_children_info = []
            for child in self.input_group.winfo_children():
                if child is self.input_header or child is self.input_summary_label:
                    continue
                try:
                    info = child.pack_info()
                except Exception:
                    info = None
                self._input_children_info.append((child, info))
                child.pack_forget()
            self._update_compact_summaries()
            try:
                self.input_summary_label.pack(fill='x', padx=4, pady=6)
            except Exception:
                pass
            try:
                self.input_toggle_btn.config(text='▸')
            except Exception:
                pass
            self.input_collapsed = True
        else:
            # Expand: restore children
            try:
                self.input_summary_label.pack_forget()
            except Exception:
                pass
            if getattr(self, '_input_children_info', None):
                for child, info in self._input_children_info:
                    try:
                        if info:
                            child.pack(**info)
                        else:
                            child.pack(fill='x')
                    except Exception:
                        try:
                            child.pack()
                        except Exception:
                            pass
            self._input_children_info = None
            try:
                self.input_toggle_btn.config(text='▾')
            except Exception:
                pass
            self.input_collapsed = False

    def toggle_trans_group(self):
        """Toggle (collapse/expand) the Transitions group independently."""
        if not getattr(self, 'trans_collapsed', False):
            self._trans_children_info = []
            for child in self.trans_group.winfo_children():
                if child is self.trans_header or child is self.trans_summary_label:
                    continue
                try:
                    info = child.pack_info()
                except Exception:
                    info = None
                self._trans_children_info.append((child, info))
                child.pack_forget()
            self._update_compact_summaries()
            try:
                self.trans_summary_label.pack(fill='x', padx=4, pady=6)
            except Exception:
                pass
            try:
                self.trans_toggle_btn.config(text='▸')
            except Exception:
                pass
            self.trans_collapsed = True
        else:
            try:
                self.trans_summary_label.pack_forget()
            except Exception:
                pass
            if getattr(self, '_trans_children_info', None):
                for child, info in self._trans_children_info:
                    try:
                        if info:
                            child.pack(**info)
                        else:
                            child.pack(fill='x')
                    except Exception:
                        try:
                            child.pack()
                        except Exception:
                            pass
            self._trans_children_info = None
            try:
                self.trans_toggle_btn.config(text='▾')
            except Exception:
                pass
            self.trans_collapsed = False

    def toggle_theme(self):
        style = ttk.Style()
        if self.theme == "dark":
            # Switch to light theme
            self.theme = "light"
            bg_color = "#ffffff"
            panel_bg = "#e8f0ff"  # slightly stronger contrast
            accent = "#0b57d0"
            text_fg = "#16263b"
            entry_bg = "#ffffff"
            btn_active = "#bbdefb"
            # Update ttk styles
            style.configure("TFrame", background=panel_bg)
            style.configure("TLabel", background=panel_bg, foreground=text_fg)
            style.configure("TButton", background=accent, foreground="#ffffff")
            style.configure("Header.TLabel", foreground=accent, background=panel_bg)
            style.configure("Group.TLabelframe", background=panel_bg)
            style.configure("Group.TLabelframe.Label", background=panel_bg, foreground=accent)
            style.configure("TEntry", fieldbackground=entry_bg, foreground=text_fg)
            style.map("TButton", background=[("active", btn_active)])
            # Update root and widget colors
            self.root.configure(bg=bg_color)
            self.trans_text.configure(bg=entry_bg, fg=text_fg, insertbackground=text_fg)
            self.log_text.configure(bg=entry_bg, fg=text_fg, insertbackground=text_fg)
            # Update canvases theme attributes and backgrounds
            for c in (self.canvas_orig, self.canvas_res):
                c.configure(bg=bg_color)
                c._canvas_bg = bg_color
                c.col_state_fill = "#ffffff"
                c.col_state_outline = "#0b57d0"
                c.col_start_fill = "#bbdefb"
                c.col_start_outline = "#083a8a"
                c.col_final_outline = "#b71c1c"
                c.col_edge = "#212121"
                c.col_text = "#16263b"
                c.label_bg = "#fff9c4"
                c.label_text_color = "#b71c1c"
            # Update button label
            self.theme_btn.config(text="Switch to Dark Theme")
        else:
            # Switch to dark theme
            self.theme = "dark"
            bg_color = "#162029"
            panel_bg = "#1f2b2f"
            accent = "#4dd0e1"
            text_fg = "#e6f2f1"
            entry_bg = "#1c2629"
            btn_active = "#0f1a1c"
            style.configure("TFrame", background=panel_bg)
            style.configure("TLabel", background=panel_bg, foreground=text_fg)
            style.configure("TButton", background=accent, foreground="#072026")
            style.configure("Header.TLabel", foreground=accent, background=panel_bg)
            style.configure("Group.TLabelframe", background=panel_bg)
            style.configure("Group.TLabelframe.Label", background=panel_bg, foreground=accent)
            style.configure("TEntry", fieldbackground="#37474f", foreground=text_fg)
            style.map("TButton", background=[("active", btn_active)])
            self.root.configure(bg=bg_color)
            self.trans_text.configure(bg=entry_bg, fg=text_fg, insertbackground=text_fg)
            self.log_text.configure(bg=entry_bg, fg=text_fg, insertbackground=text_fg)
            for c in (self.canvas_orig, self.canvas_res):
                c.configure(bg=bg_color)
                c._canvas_bg = bg_color
                c.col_state_fill = "#213238"
                c.col_state_outline = "#26c6da"
                c.col_start_fill = "#143335"
                c.col_start_outline = "#18a999"
                c.col_final_outline = "#ff6b6b"
                c.col_edge = "#90a4ae"
                c.col_text = "#e6f2f1"
                c.label_bg = "#2b2f31"
                c.label_text_color = "#ffcccb"
            self.theme_btn.config(text="Switch to Light Theme")
        # Redraw canvases with current NFAs if available
        if self.last_original_nfa:
            self.canvas_orig.draw_nfa(self.last_original_nfa)
        else:
            self.canvas_orig.delete("all")
        if self.last_result_nfa:
            self.canvas_res.draw_nfa(self.last_result_nfa)
        else:
            self.canvas_res.delete("all")
        # Ensure popup log window uses current theme colors as well
        if hasattr(self, 'log_window_text') and self.log_window_text:
            try:
                self.log_window_text.configure(bg=self.trans_text['bg'], fg=self.trans_text['fg'], insertbackground=self.trans_text['insertbackground'])
            except Exception:
                pass

if __name__ == "__main__":
    # Create and run the GUI application.
    # Previously the script had no "main" section, so running the file launched nothing.
    root = tk.Tk()
    app = NFAApp(root)
    root.mainloop()

