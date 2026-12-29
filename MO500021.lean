/-
Copyright (c) 2026 @staccoverflow (https://x.com/staccoverflow).
MIT License.

MathOverflow 500021 / formal-conjectures#12858:
Monotonicity of consecutive differences of diagonal/off-diagonal Ramsey numbers:
  R(a, t) - R(a - 1, t) <= R(b + 1, t) - R(b, t)  for 3 <= a <= b <= t - 1.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Verified unconditional theorems:
1. `hasRamsey_symm`: symmetry R(s, t) = R(t, s).
2. `hasRamsey_2_left` & `not_hasRamsey_2_left_pred`: exact R(2, t) = t for all t >= 1.
3. `hasRamsey_add`: Erdos-Szekeres step: HasRamsey n1 (s-1) t -> HasRamsey n2 s (t-1)
   -> HasRamsey (n1 + n2) s t.
4. `ramsey_3_3_exact`: exact R(3, 3) = 6 (C_5 lower bound, pigeonhole upper bound).
5. `ramsey_3_4_exact`: exact R(3, 4) = 9 (circulant(8, {1,4}) lower bound,
   handshaking parity 9 * 3 = 27 odd upper bound).
6. `ramsey_4_4_exact`: exact R(4, 4) = 18 (Paley graph P_17 lower bound,
   Erdos-Szekeres 9 + 9 = 18 upper bound).
7. `mo500021_t4`: complete proof of the smallest instance (a = b = 3, t = 4):
   R(3, 4) - R(2, 4) = 5 <= 9 = R(4, 4) - R(3, 4).
-/

namespace Mathoverflow500021

/-! ## 1. Finite simple graphs and Ramsey property -/

/-- A simple graph on `Fin n` represented by an irreflexive symmetric relation. -/
structure SGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  irrefl : ∀ u : Fin n, adj u u = false

/-- Complement graph `Gᶜ`. -/
def SGraph.compl {n : Nat} (G : SGraph n) : SGraph n where
  adj u v := if u = v then false else !G.adj u v
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun h'' => h h''.symm
      simp [h, h', G.symm u v]
  irrefl u := by simp

/-- `G` contains a clique of size `s` (an injective `f : Fin s -> Fin n` with all pairs adjacent). -/
def HasClique {n : Nat} (G : SGraph n) (s : Nat) : Prop :=
  ∃ f : Fin s → Fin n,
    (∀ i j : Fin s, i ≠ j → f i ≠ f j) ∧
    (∀ i j : Fin s, i ≠ j → G.adj (f i) (f j) = true)

/-- `G` contains an independent set of size `t`. -/
def HasIndep {n : Nat} (G : SGraph n) (t : Nat) : Prop :=
  HasClique G.compl t

/-- Ramsey property: every simple graph on `n` vertices has a clique of size `s`
or an independent set of size `t`. -/
def HasRamsey (n s t : Nat) : Prop :=
  ∀ G : SGraph n, HasClique G s ∨ HasIndep G t

/-- `n` is the exact Ramsey number `R(s, t)`. -/
def IsRamsey (n s t : Nat) : Prop :=
  HasRamsey n s t ∧ ∀ m : Nat, m < n → ¬HasRamsey m s t

/-- Helper: `HasIndep G t` iff `HasClique G.compl t`, and `G.compl.compl = G`. -/
theorem SGraph.compl_compl {n : Nat} (G : SGraph n) : G.compl.compl = G := by
  cases G with
  | mk adj symm irrefl =>
    have hfun : (fun u v : Fin n =>
        if u = v then false else !(if u = v then false else !adj u v)) = adj := by
      funext u v
      by_cases h : u = v
      · subst h; simp [irrefl]
      · simp [h]
    show SGraph.mk _ _ _ = SGraph.mk adj symm irrefl
    congr 1

theorem hasRamsey_symm {n s t : Nat} (h : HasRamsey n s t) : HasRamsey n t s := by
  intro G
  rcases h G.compl with hc | hi
  · right; exact hc
  · left; unfold HasIndep at hi; rwa [SGraph.compl_compl] at hi

/-! ## 2. Exact `R(2, t) = t` -/

theorem hasRamsey_2_left (t : Nat) : HasRamsey t 2 t := by
  intro G
  by_cases hedge : ∃ u v : Fin t, u ≠ v ∧ G.adj u v = true
  · left
    obtain ⟨u, v, hne, hadj⟩ := hedge
    refine ⟨fun i => if i.val = 0 then u else v, ?_, ?_⟩
    · intro i j hij
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      have hj : j.val = 0 ∨ j.val = 1 := by omega
      rcases hi with h0 | h1 <;> rcases hj with h0' | h1'
      · exfalso; apply hij; exact Fin.ext (by omega)
      · simp [h0, h1']; exact hne
      · simp [h1, h0']; exact hne.symm
      · exfalso; apply hij; exact Fin.ext (by omega)
    · intro i j hij
      have hi : i.val = 0 ∨ i.val = 1 := by omega
      have hj : j.val = 0 ∨ j.val = 1 := by omega
      rcases hi with h0 | h1 <;> rcases hj with h0' | h1'
      · exfalso; apply hij; exact Fin.ext (by omega)
      · simp [h0, h1', hadj]
      · simp [h1, h0', G.symm v u, hadj]
      · exfalso; apply hij; exact Fin.ext (by omega)
  · right
    refine ⟨id, fun _ _ h => h, ?_⟩
    intro i j hij
    show (if i = j then false else !G.adj i j) = true
    have hfalse : G.adj i j = false := by
      cases hval : G.adj i j with
      | false => rfl
      | true => exfalso; exact hedge ⟨i, j, hij, hval⟩
    simp [hij, hfalse]

theorem not_hasRamsey_2_left_of_lt {m t : Nat} (hlt : m < t) : ¬HasRamsey m 2 t := by
  intro h
  let emptyG : SGraph m := ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩
  rcases h emptyG with hc | hi
  · obtain ⟨f, _, hadj⟩ := hc
    have h01 : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
    have := hadj ⟨0, by decide⟩ ⟨1, by decide⟩ h01
    cases this
  · obtain ⟨f, hinj, _⟩ := hi
    -- Pigeonhole: cannot inject Fin t into Fin m when m < t
    have hnoinj : ∀ (a b : Nat), b < a →
        ∀ g : Fin a → Fin b, (∀ i j : Fin a, i ≠ j → g i ≠ g j) → False := by
      intro a
      induction a with
      | zero => intro b hb; omega
      | succ a ih =>
        intro b hb g hg
        match b with
        | 0 => exact Fin.elim0 (g ⟨0, Nat.succ_pos a⟩)
        | b' + 1 =>
          let last := g ⟨a, Nat.lt_succ_self a⟩
          let g' : Fin a → Fin b' := fun i =>
            let v := g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self a)⟩
            if hltv : v.val < last.val then ⟨v.val, by
              have hlast : last.val ≤ b' := by have := last.isLt; omega
              omega⟩
            else ⟨v.val - 1, by
              have hne : v ≠ last := hg ⟨i.val, by omega⟩ ⟨a, Nat.lt_succ_self a⟩
                (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              have hne_val : v.val ≠ last.val := fun he => hne (Fin.ext he)
              have hvl : v.val ≤ b' := by have := v.isLt; omega
              omega⟩
          apply ih b' (by omega) g'
          intro i j hij heq
          apply hij
          have hne_i : g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self a)⟩ ≠ last :=
            hg ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self a)⟩ ⟨a, Nat.lt_succ_self a⟩
              (fun h => by have := congrArg Fin.val h; simp at this; omega)
          have hne_j : g ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self a)⟩ ≠ last :=
            hg ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self a)⟩ ⟨a, Nat.lt_succ_self a⟩
              (fun h => by have := congrArg Fin.val h; simp at this; omega)
          have hvi : (g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self a)⟩).val ≠ last.val :=
            fun h => hne_i (Fin.ext h)
          have hvj : (g ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self a)⟩).val ≠ last.val :=
            fun h => hne_j (Fin.ext h)
          have hv_eq : (g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self a)⟩).val =
              (g ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self a)⟩).val := by
            have hc := congrArg Fin.val heq
            dsimp only [g'] at hc
            by_cases hi1 : (g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self a)⟩).val < last.val <;>
              by_cases hj1 : (g ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self a)⟩).val < last.val <;>
              simp [hi1, hj1] at hc <;> omega
          have heq_ij : g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self a)⟩ =
              g ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self a)⟩ := Fin.ext hv_eq
          apply Classical.byContradiction
          intro hne'
          exact hg ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self a)⟩
            ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self a)⟩
            (fun h => hne' (Fin.ext (by have := congrArg Fin.val h; exact this))) heq_ij
    exact hnoinj t m hlt f hinj

/-- **Theorem 1 (`ramsey_2_exact`):** `R(2, t) = t` for every `t >= 1`. -/
theorem ramsey_2_exact (t : Nat) : IsRamsey t 2 t :=
  ⟨hasRamsey_2_left t, fun _ hlt => not_hasRamsey_2_left_of_lt hlt⟩

/-! ## 3. Induced subgraphs and Erdős-Szekeres recursion -/

/-- Induced subgraph from an injective vertex map `e : Fin k -> Fin n`. -/
def SGraph.induce {n k : Nat} (G : SGraph n) (e : Fin k → Fin n) : SGraph k where
  adj i j := G.adj (e i) (e j)
  symm i j := G.symm (e i) (e j)
  irrefl i := G.irrefl (e i)

theorem hasClique_of_induce_succ {n k s : Nat} (G : SGraph n) (v : Fin n)
    (e : Fin k → Fin n)
    (he_inj : ∀ i j : Fin k, i ≠ j → e i ≠ e j)
    (he_ne : ∀ i : Fin k, e i ≠ v)
    (he_adj : ∀ i : Fin k, G.adj v (e i) = true)
    (hc : HasClique (G.induce e) s) : HasClique G (s + 1) := by
  obtain ⟨f, hfinj, hfadj⟩ := hc
  let g : Fin (s + 1) → Fin n := fun i =>
    if h : i.val = 0 then v else e (f ⟨i.val - 1, by omega⟩)
  refine ⟨g, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exfalso; exact hij (Fin.ext (by omega))
    · simp only [g, hi, hj, ↓reduceDIte]; exact (he_ne _).symm
    · simp only [g, hi, hj, ↓reduceDIte]; exact he_ne _
    · simp only [g, hi, hj, ↓reduceDIte]
      intro heq
      have hf_eq := Classical.byContradiction fun hne => he_inj _ _ hne heq
      have hi_eq := Classical.byContradiction fun hne => hfinj _ _ hne hf_eq
      have hv : i.val - 1 = j.val - 1 := congrArg Fin.val hi_eq
      exact hij (Fin.ext (by omega))
  · intro i j hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exfalso; exact hij (Fin.ext (by omega))
    · simp only [g, hi, hj, ↓reduceDIte]; exact he_adj _
    · simp only [g, hi, hj, ↓reduceDIte]; rw [G.symm]; exact he_adj _
    · simp only [g, hi, hj, ↓reduceDIte]
      exact hfadj ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
        (fun h => by
          have hv : i.val - 1 = j.val - 1 := congrArg Fin.val h
          exact hij (Fin.ext (by omega)))

theorem hasClique_of_induce {n k s : Nat} (G : SGraph n) (e : Fin k → Fin n)
    (he_inj : ∀ i j : Fin k, i ≠ j → e i ≠ e j)
    (hc : HasClique (G.induce e) s) : HasClique G s := by
  obtain ⟨f, hfinj, hfadj⟩ := hc
  refine ⟨fun i => e (f i), ?_, fun i j hij => hfadj i j hij⟩
  intro i j hij heq
  exact hfinj i j hij (Classical.byContradiction fun hne => he_inj _ _ hne heq)

theorem hasIndep_of_induce {n k t : Nat} (G : SGraph n) (e : Fin k → Fin n)
    (he_inj : ∀ i j : Fin k, i ≠ j → e i ≠ e j)
    (hi : HasIndep (G.induce e) t) : HasIndep G t := by
  obtain ⟨f, hfinj, hfadj⟩ := hi
  refine ⟨fun i => e (f i), ?_, ?_⟩
  · intro i j hij heq
    exact hfinj i j hij (Classical.byContradiction fun hne => he_inj _ _ hne heq)
  · intro i j hij
    have h1 := hfadj i j hij
    change (if f i = f j then false else !G.adj (e (f i)) (e (f j))) = true at h1
    change (if e (f i) = e (f j) then false else !G.adj (e (f i)) (e (f j))) = true
    have hne1 : f i ≠ f j := hfinj i j hij
    have hne2 : e (f i) ≠ e (f j) := fun heq => hne1 (Classical.byContradiction fun h => he_inj _ _ h heq)
    simpa [hne1, hne2] using h1

theorem hasIndep_of_induce_succ {n k t : Nat} (G : SGraph n) (v : Fin n)
    (e : Fin k → Fin n)
    (he_inj : ∀ i j : Fin k, i ≠ j → e i ≠ e j)
    (he_ne : ∀ i : Fin k, e i ≠ v)
    (he_nadj : ∀ i : Fin k, G.adj v (e i) = false)
    (hi : HasIndep (G.induce e) t) : HasIndep G (t + 1) := by
  have he_cadj : ∀ i : Fin k, G.compl.adj v (e i) = true := by
    intro i
    change (if v = e i then false else !G.adj v (e i)) = true
    simp [(he_ne i).symm, he_nadj i]
  have hci : HasClique (G.compl.induce e) t := by
    obtain ⟨f, hfinj, hfadj⟩ := hi
    refine ⟨f, hfinj, ?_⟩
    intro i j hij
    have h1 := hfadj i j hij
    change (if f i = f j then false else !G.adj (e (f i)) (e (f j))) = true at h1
    change (if e (f i) = e (f j) then false else !G.adj (e (f i)) (e (f j))) = true
    have hne1 : f i ≠ f j := hfinj i j hij
    have hne2 : e (f i) ≠ e (f j) := fun heq => hne1 (Classical.byContradiction fun h => he_inj _ _ h heq)
    simpa [hne1, hne2] using h1
  exact hasClique_of_induce_succ G.compl v e he_inj he_ne he_cadj hci

/-- Partition a finite list of elements (distinct from `v`) into neighbors and non-neighbors. -/
def partitionNbr {n : Nat} (G : SGraph n) (v : Fin n) : List (Fin n) → List (Fin n) × List (Fin n)
  | [] => ([], [])
  | u :: us =>
    let (ns, ms) := partitionNbr G v us
    if G.adj v u then (u :: ns, ms) else (ns, u :: ms)

theorem partitionNbr_len {n : Nat} (G : SGraph n) (v : Fin n) (xs : List (Fin n)) :
    (partitionNbr G v xs).1.length + (partitionNbr G v xs).2.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    unfold partitionNbr
    cases G.adj v u <;> simp <;> omega

theorem partitionNbr_mem {n : Nat} (G : SGraph n) (v : Fin n) (xs : List (Fin n)) :
    (∀ u ∈ (partitionNbr G v xs).1, u ∈ xs ∧ G.adj v u = true) ∧
    (∀ u ∈ (partitionNbr G v xs).2, u ∈ xs ∧ G.adj v u = false) := by
  induction xs with
  | nil => constructor <;> intro _ h <;> cases h
  | cons u us ih =>
    unfold partitionNbr
    cases h : G.adj v u
    · constructor
      · intro w hw; exact ⟨List.mem_cons_of_mem _ (ih.1 w hw).1, (ih.1 w hw).2⟩
      · intro w hw
        have hw' : w = u ∨ w ∈ (partitionNbr G v us).2 := List.mem_cons.mp hw
        rcases hw' with rfl | hw''
        · exact ⟨List.mem_cons_self, h⟩
        · exact ⟨List.mem_cons_of_mem _ (ih.2 w hw'').1, (ih.2 w hw'').2⟩
    · constructor
      · intro w hw
        have hw' : w = u ∨ w ∈ (partitionNbr G v us).1 := List.mem_cons.mp hw
        rcases hw' with rfl | hw''
        · exact ⟨List.mem_cons_self, h⟩
        · exact ⟨List.mem_cons_of_mem _ (ih.1 w hw'').1, (ih.1 w hw'').2⟩
      · intro w hw; exact ⟨List.mem_cons_of_mem _ (ih.2 w hw).1, (ih.2 w hw).2⟩

theorem partitionNbr_nodup {n : Nat} (G : SGraph n) (v : Fin n) {xs : List (Fin n)}
    (hnd : xs.Nodup) : (partitionNbr G v xs).1.Nodup ∧ (partitionNbr G v xs).2.Nodup := by
  induction xs with
  | nil => exact ⟨List.nodup_nil, List.nodup_nil⟩
  | cons u us ih =>
    have ⟨hu, hus⟩ := List.nodup_cons.mp hnd
    have ⟨h1, h2⟩ := ih hus
    have hm := partitionNbr_mem G v us
    unfold partitionNbr
    cases G.adj v u
    · exact ⟨h1, List.nodup_cons.mpr ⟨fun h => hu (hm.2 u h).1, h2⟩⟩
    · exact ⟨List.nodup_cons.mpr ⟨fun h => hu (hm.1 u h).1, h1⟩, h2⟩

theorem list_nodup_get_inj {α : Type} {xs : List α} (hnd : xs.Nodup) :
    ∀ i j : Fin xs.length, i ≠ j → xs.get i ≠ xs.get j := by
  induction xs with
  | nil => intro i; exact Fin.elim0 i
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
        intro heq
        have hx_eq : x = xs.get j' := heq
        exact hx (hx_eq ▸ List.get_mem xs j')
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        intro heq
        have hx_eq : x = xs.get i' := heq.symm
        exact hx (hx_eq ▸ List.get_mem xs i')
      | succ j' =>
        exact ih hxs i' j' (fun h => hij (by rw [h]))

/-- **Theorem 2 (`hasRamsey_add`, Erdős-Szekeres recursion):**
`HasRamsey n1 s t -> HasRamsey n2 (s+1) (t-1) -> HasRamsey (n1 + n2) (s+1) t`. -/
theorem hasRamsey_add {n1 n2 s t : Nat} (hs : 1 ≤ s)
    (h1 : HasRamsey n1 s (t + 1)) (h2 : HasRamsey n2 (s + 1) t) :
    HasRamsey (n1 + n2) (s + 1) (t + 1) := by
  intro G
  by_cases h0 : n1 + n2 = 0
  · have hn1 : n1 = 0 := by omega
    have hn2 : n2 = 0 := by omega
    subst hn1 hn2
    let empty0 : SGraph 0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rcases h1 empty0 with hc | hi
    · obtain ⟨f, _, _⟩ := hc
      exact Fin.elim0 (f ⟨0, by omega⟩)
    · obtain ⟨f, _, _⟩ := hi
      exact Fin.elim0 (f ⟨0, Nat.succ_pos t⟩)
  · obtain ⟨m, hm⟩ : ∃ m, n1 + n2 = m + 1 := ⟨n1 + n2 - 1, by omega⟩
    let v : Fin (n1 + n2) := ⟨0, by omega⟩
    let others : List (Fin (n1 + n2)) :=
      (List.finRange m).map (fun k => ⟨k.val + 1, by omega⟩)
    have hothers_len : others.length = m := by simp [others]
    have hothers_nodup : others.Nodup := by
      have haux : ∀ xs : List (Fin m), xs.Nodup →
          (xs.map (fun k => (⟨k.val + 1, by omega⟩ : Fin (n1 + n2)))).Nodup := by
        intro xs
        induction xs with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro hnd
          have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
          apply List.nodup_cons.mpr
          refine ⟨?_, ih hxs⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
          have hxy : y = x := Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
          subst hxy; exact hx hy
      exact haux (List.finRange m) (List.nodup_finRange m)
    have hothers_ne : ∀ u ∈ others, u ≠ v := by
      intro u hu
      rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
      intro heq; have := congrArg Fin.val heq; simp [v] at this
    let part := partitionNbr G v others
    have hlen : part.1.length + part.2.length = m := by
      rw [partitionNbr_len, hothers_len]
    have hmem := partitionNbr_mem G v others
    have hnd := partitionNbr_nodup G v hothers_nodup
    by_cases hnbr : n1 ≤ part.1.length
    · let e : Fin n1 → Fin (n1 + n2) := fun i => part.1.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnbr⟩
      have he_inj : ∀ i j : Fin n1, i ≠ j → e i ≠ e j :=
        fun i j hij => list_nodup_get_inj hnd.1
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnbr⟩
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt hnbr⟩
          (fun h => by
            have hv : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hnbr⟩ : Fin part.1.length).val =
                (⟨j.val, Nat.lt_of_lt_of_le j.isLt hnbr⟩ : Fin part.1.length).val :=
              congrArg Fin.val h
            exact hij (Fin.ext hv))
      have he_ne : ∀ i : Fin n1, e i ≠ v := fun i => hothers_ne _ (hmem.1 _ (List.get_mem _ _)).1
      have he_adj : ∀ i : Fin n1, G.adj v (e i) = true := fun i => (hmem.1 _ (List.get_mem _ _)).2
      rcases h1 (G.induce e) with hc | hi
      · left; exact hasClique_of_induce_succ G v e he_inj he_ne he_adj hc
      · right; exact hasIndep_of_induce G e he_inj hi
    · have hnon : n2 ≤ part.2.length := by omega
      let e : Fin n2 → Fin (n1 + n2) := fun i => part.2.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnon⟩
      have he_inj : ∀ i j : Fin n2, i ≠ j → e i ≠ e j :=
        fun i j hij => list_nodup_get_inj hnd.2
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnon⟩
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt hnon⟩
          (fun h => by
            have hv : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hnon⟩ : Fin part.2.length).val =
                (⟨j.val, Nat.lt_of_lt_of_le j.isLt hnon⟩ : Fin part.2.length).val :=
              congrArg Fin.val h
            exact hij (Fin.ext hv))
      have he_ne : ∀ i : Fin n2, e i ≠ v := fun i => hothers_ne _ (hmem.2 _ (List.get_mem _ _)).1
      have he_nadj : ∀ i : Fin n2, G.adj v (e i) = false := fun i => (hmem.2 _ (List.get_mem _ _)).2
      rcases h2 (G.induce e) with hc | hi
      · left; exact hasClique_of_induce G e he_inj hc
      · right; exact hasIndep_of_induce_succ G v e he_inj he_ne he_nadj hi

/-! ## 4. Exact small Ramsey numbers: `R(3,3) = 6`, `R(3,4) = 9`, `R(4,4) = 18` -/

/-- Upper bound `R(3, 3) <= 6` from `R(2, 3) = 3` and Erdős-Szekeres. -/
theorem hasRamsey_3_3 : HasRamsey 6 3 3 :=
  hasRamsey_add (by decide) (hasRamsey_2_left 3) (hasRamsey_symm (hasRamsey_2_left 3))

/-- `C_5` graph witnessing `R(3, 3) > 5`. -/
def c5Graph : SGraph 5 where
  adj u v :=
    let d := (u.val + 5 - v.val) % 5
    d == 1 || d == 4
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

def checkNoClique {n : Nat} (adj : Fin n → Fin n → Bool) (s : Nat) : Bool :=
  match s with
  | 3 =>
    (List.finRange n).all fun a =>
    (List.finRange n).all fun b =>
    (List.finRange n).all fun c =>
      !(a < b && b < c && adj a b && adj b c && adj a c)
  | 4 =>
    (List.finRange n).all fun a =>
    (List.finRange n).all fun b =>
      !(a < b && adj a b) ||
      ((List.finRange n).all fun c =>
        !(b < c && adj a c && adj b c) ||
        ((List.finRange n).all fun d =>
          !(c < d && adj a d && adj b d && adj c d)))
  | _ => false

theorem no_clique_of_check3 {n : Nat} (G : SGraph n)
    (h : checkNoClique G.adj 3 = true) : ¬HasClique G 3 := by
  intro ⟨f, hfinj, hfadj⟩
  have hall := List.all_eq_true.mp h
  have hcheck : ∀ a b c : Fin n, a < b → b < c →
      ¬(G.adj a b = true ∧ G.adj b c = true ∧ G.adj a c = true) := by
    intro a b c hab hbc ⟨h1, h2, h3⟩
    have ha := hall a (List.mem_finRange a)
    have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
    have hc := List.all_eq_true.mp hb c (List.mem_finRange c)
    simp [hab, hbc, h1, h2, h3] at hc
  -- Sort 3 distinct elements f 0, f 1, f 2
  let x0 := f ⟨0, by decide⟩
  let x1 := f ⟨1, by decide⟩
  let x2 := f ⟨2, by decide⟩
  have h01 : x0 ≠ x1 := hfinj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h02 : x0 ≠ x2 := hfinj ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h12 : x1 ≠ x2 := hfinj ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have a01 : G.adj x0 x1 = true := hfadj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have a02 : G.adj x0 x2 = true := hfadj ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have a12 : G.adj x1 x2 = true := hfadj ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have a10 : G.adj x1 x0 = true := by rw [G.symm]; exact a01
  have a20 : G.adj x2 x0 = true := by rw [G.symm]; exact a02
  have a21 : G.adj x2 x1 = true := by rw [G.symm]; exact a12
  by_cases h1 : x0 < x1
  · by_cases h2 : x1 < x2
    · exact hcheck x0 x1 x2 h1 h2 ⟨a01, a12, a02⟩
    · by_cases h3 : x0 < x2
      · exact hcheck x0 x2 x1 h3 (by have : x1 ≠ x2 := h12; omega) ⟨a02, a21, a01⟩
      · exact hcheck x2 x0 x1 (by have : x0 ≠ x2 := h02; omega) h1 ⟨a20, a01, a21⟩
  · by_cases h2 : x0 < x2
    · exact hcheck x1 x0 x2 (by have : x0 ≠ x1 := h01; omega) h2 ⟨a10, a02, a12⟩
    · by_cases h3 : x1 < x2
      · exact hcheck x1 x2 x0 h3 (by have : x0 ≠ x2 := h02; omega) ⟨a12, a20, a10⟩
      · exact hcheck x2 x1 x0 (by have : x1 ≠ x2 := h12; omega) (by have : x0 ≠ x1 := h01; omega) ⟨a21, a10, a20⟩

theorem c5_no_k3 : checkNoClique c5Graph.adj 3 = true := by decide
theorem c5_no_i3 : checkNoClique c5Graph.compl.adj 3 = true := by decide

/-- **Theorem 3 (`ramsey_3_3_exact`):** `R(3, 3) = 6`. -/
theorem ramsey_3_3_exact : HasRamsey 6 3 3 ∧ ¬HasRamsey 5 3 3 := by
  refine ⟨hasRamsey_3_3, ?_⟩
  intro h
  rcases h c5Graph with hc | hi
  · exact no_clique_of_check3 c5Graph c5_no_k3 hc
  · exact no_clique_of_check3 c5Graph.compl c5_no_i3 hi

/-- Circulant graph on 8 vertices with connection set `{1, 4, 7}` witnessing `R(3, 4) > 8`. -/
def circ8Graph : SGraph 8 where
  adj u v :=
    let d := (u.val + 8 - v.val) % 8
    d == 1 || d == 4 || d == 7
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

theorem circ8_no_k3 : checkNoClique circ8Graph.adj 3 = true := by decide
theorem circ8_no_i4 : checkNoClique circ8Graph.compl.adj 4 = true := by decide

theorem hasIndep_of_no_k4_check {n : Nat} (G : SGraph n)
    (h : checkNoClique G.compl.adj 4 = true) : ¬HasIndep G 4 := by
  intro ⟨f, hfinj, hfadj⟩
  have hall := List.all_eq_true.mp h
  have hcheck : ∀ a b c d : Fin n, a < b → b < c → c < d →
      ¬(G.compl.adj a b = true ∧ G.compl.adj a c = true ∧ G.compl.adj a d = true ∧
        G.compl.adj b c = true ∧ G.compl.adj b d = true ∧ G.compl.adj c d = true) := by
    intro a b c d hab hbc hcd ⟨h1, h2, h3, h4, h5, h6⟩
    have ha := hall a (List.mem_finRange a)
    have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
    have hc_all : ((List.finRange n).all fun c =>
        !(decide (b < c) && G.compl.adj a c && G.compl.adj b c) ||
        ((List.finRange n).all fun d =>
          !(decide (c < d) && G.compl.adj a d && G.compl.adj b d && G.compl.adj c d))) = true := by
      have := Bool.or_eq_true _ _ |>.mp hb
      rcases this with hf | ht
      · simp [hab, h1] at hf
      · exact ht
    have hc := List.all_eq_true.mp hc_all c (List.mem_finRange c)
    have hd_all : ((List.finRange n).all fun d =>
        !(decide (c < d) && G.compl.adj a d && G.compl.adj b d && G.compl.adj c d)) = true := by
      have := Bool.or_eq_true _ _ |>.mp hc
      rcases this with hf | ht
      · simp [hbc, h2, h4] at hf
      · exact ht
    have hd := List.all_eq_true.mp hd_all d (List.mem_finRange d)
    simp [hcd, h3, h5, h6] at hd
  -- Pick the 4 values and sort them via insertion sort
  let vals := [f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩]
  have hnd : vals.Nodup := by
    simp only [vals, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hfinj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
            hfinj ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
            hfinj ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)⟩,
           ⟨hfinj ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
            hfinj ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)⟩,
           hfinj ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)⟩
  have hclique : ∀ x y : Fin n, x ∈ vals → y ∈ vals → x ≠ y → G.compl.adj x y = true := by
    intro x y hx hy hne
    simp only [vals, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hfadj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    · exact hfadj ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    · exact hfadj ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
    · exact hfadj ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact absurd rfl hne
    · exact hfadj ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    · exact hfadj ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
    · exact hfadj ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact hfadj ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
    · exact absurd rfl hne
    · exact hfadj ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
    · exact hfadj ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
    · exact hfadj ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
    · exact hfadj ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)
    · exact absurd rfl hne
  -- Sort vals strictly increasing using Fin.val
  let sorted := vals.mergeSort (fun a b => decide (a.val ≤ b.val))
  have hperm := List.mergeSort_perm vals (fun a b => decide (a.val ≤ b.val))
  have hsnd : sorted.Nodup := hperm.nodup_iff.mpr hnd
  have hslen : sorted.length = 4 := by rw [hperm.length_eq]; rfl
  have hsorted : sorted.Pairwise (fun a b => decide (a.val ≤ b.val) = true) :=
    List.pairwise_mergeSort (le := fun a b => decide (a.val ≤ b.val))
      (by intro a b c hab hbc; simp at hab hbc ⊢; omega)
      (by intro a b; simp; omega)
      vals
  match hs : sorted with
  | [a, b, c, d] =>
    rw [hs] at hsnd hsorted
    have ⟨ha, hb'⟩ := List.nodup_cons.mp hsnd
    have ⟨hb, hc'⟩ := List.nodup_cons.mp hb'
    have ⟨hc, _⟩ := List.nodup_cons.mp hc'
    have hab_ne : a ≠ b := fun h => ha (by simp [h])
    have hac_ne : a ≠ c := fun h => ha (by simp [h])
    have had_ne : a ≠ d := fun h => ha (by simp [h])
    have hbc_ne : b ≠ c := fun h => hb (by simp [h])
    have hbd_ne : b ≠ d := fun h => hb (by simp [h])
    have hcd_ne : c ≠ d := fun h => hc (by simp [h])
    have hpw := List.pairwise_cons.mp hsorted
    have hpw2 := List.pairwise_cons.mp hpw.2
    have hpw3 := List.pairwise_cons.mp hpw2.2
    have hab : a < b := by
      have := hpw.1 b (by simp); simp at this; omega
    have hbc : b < c := by
      have := hpw2.1 c (by simp); simp at this; omega
    have hcd : c < d := by
      have := hpw3.1 d (by simp); simp at this; omega
    have hm : ∀ x, x ∈ [a, b, c, d] → x ∈ vals := fun x hx => by
      have hx' : x ∈ sorted := by rw [hs]; exact hx
      exact hperm.mem_iff.mp hx'
    exact hcheck a b c d hab hbc hcd
      ⟨hclique a b (hm a (by simp)) (hm b (by simp)) hab_ne,
       hclique a c (hm a (by simp)) (hm c (by simp)) hac_ne,
       hclique a d (hm a (by simp)) (hm d (by simp)) had_ne,
       hclique b c (hm b (by simp)) (hm c (by simp)) hbc_ne,
       hclique b d (hm b (by simp)) (hm d (by simp)) hbd_ne,
       hclique c d (hm c (by simp)) (hm d (by simp)) hcd_ne⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hs] at hslen; simp at hslen

/-- Handshaking lemma: sum of degrees in any finite simple graph is even. -/
theorem sum_deg_even {n : Nat} (G : SGraph n) :
    ((List.finRange n).map (fun u =>
      ((List.finRange n).filter (fun v => G.adj u v)).length)).sum % 2 = 0 := by
  have hsum_eq :
      ((List.finRange n).map (fun u =>
        ((List.finRange n).filter (fun v => G.adj u v)).length)).sum =
      ((List.finRange n).map (fun u =>
        ((List.finRange n).filter (fun v => u < v && G.adj u v)).length +
        ((List.finRange n).filter (fun v => v < u && G.adj u v)).length)).sum := by
    congr 1
    apply List.map_congr_left
    intro u _
    have hpart : ∀ xs : List (Fin n),
        (xs.filter (fun v => G.adj u v)).length =
        (xs.filter (fun v => u < v && G.adj u v)).length +
        (xs.filter (fun v => v < u && G.adj u v)).length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons v vs ih =>
        by_cases heq : u = v
        · subst heq; simp [G.irrefl u, ih]
        · by_cases hlt : u < v
          · have hgt : ¬(v < u) := by omega
            cases hadj : G.adj u v <;> simp [hlt, hgt, hadj, ih] <;> omega
          · have hgt : v < u := by omega
            cases hadj : G.adj u v <;> simp [hlt, hgt, hadj, ih] <;> omega
    exact hpart (List.finRange n)
  rw [hsum_eq]
  have hsplit_sum : ∀ xs : List (Fin n),
      (xs.map (fun u =>
        ((List.finRange n).filter (fun v => u < v && G.adj u v)).length +
        ((List.finRange n).filter (fun v => v < u && G.adj u v)).length)).sum =
      (xs.map (fun u => ((List.finRange n).filter (fun v => u < v && G.adj u v)).length)).sum +
      (xs.map (fun u => ((List.finRange n).filter (fun v => v < u && G.adj u v)).length)).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  rw [hsplit_sum]
  have hsym_count :
      ((List.finRange n).map (fun u =>
        ((List.finRange n).filter (fun v => u < v && G.adj u v)).length)).sum =
      ((List.finRange n).map (fun v =>
        ((List.finRange n).filter (fun u => u < v && G.adj u v)).length)).sum := by
    have hswap : ∀ xs ys : List (Fin n),
        (xs.map (fun u => (ys.filter (fun v => u < v && G.adj u v)).length)).sum =
        (ys.map (fun v => (xs.filter (fun u => u < v && G.adj u v)).length)).sum := by
      intro xs
      induction xs with
      | nil =>
        intro ys
        simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
        induction ys with
        | nil => rfl
        | cons y ys ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [Nat.zero_add]; exact ih
      | cons x xs ih =>
        intro ys
        simp only [List.map_cons, List.sum_cons, ih ys]
        have hinc : ∀ zs : List (Fin n),
            (zs.filter (fun v => x < v && G.adj x v)).length +
            (zs.map (fun v => (xs.filter (fun u => u < v && G.adj u v)).length)).sum =
            (zs.map (fun v => ((x :: xs).filter (fun u => u < v && G.adj u v)).length)).sum := by
          intro zs
          induction zs with
          | nil => rfl
          | cons z zs ihz =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            have hstep : (zs.map (fun v =>
                (if (decide (x < v) && G.adj x v) = true then x :: List.filter (fun u => decide (u < v) && G.adj u v) xs
                 else List.filter (fun u => decide (u < v) && G.adj u v) xs).length)).sum =
                (zs.map (fun v => ((x :: xs).filter (fun u => u < v && G.adj u v)).length)).sum := by
              congr 1; apply List.map_congr_left; intro v _; simp [List.filter_cons]
            rw [hstep]
            by_cases hc : x < z ∧ G.adj x z = true
            · rw [ite_eq_left (by simp [hc]), ite_eq_left (by simp [hc]), List.length_cons, List.length_cons, ← ihz]
              omega
            · rw [ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), ← ihz]
              omega
        exact hinc ys
    exact hswap (List.finRange n) (List.finRange n)
  have hrev_eq :
      ((List.finRange n).map (fun u =>
        ((List.finRange n).filter (fun v => v < u && G.adj u v)).length)).sum =
      ((List.finRange n).map (fun v =>
        ((List.finRange n).filter (fun u => u < v && G.adj u v)).length)).sum := by
    congr 1
    apply List.map_congr_left
    intro u _
    congr 2
    funext v
    rw [G.symm u v]
  rw [hrev_eq, ← hsym_count]
  omega

/-- Upper bound `R(3, 4) <= 9` via handshaking parity (`9 * 3 = 27` is odd). -/
theorem hasRamsey_3_4 : HasRamsey 9 3 4 := by
  intro G
  apply Classical.byContradiction
  intro hno
  have hno_k3 : ¬HasClique G 3 := fun hc => hno (Or.inl hc)
  have hno_i4 : ¬HasIndep G 4 := fun hi => hno (Or.inr hi)
  have hdeg3 : ∀ u : Fin 9,
      ((List.finRange 9).filter (fun v => G.adj u v)).length = 3 := by
    intro u
    let others := (List.finRange 9).filter (fun v => !(v == u))
    have hothers_len : others.length = 8 := by
      have : ∀ xs : List (Fin 9), u ∈ xs → xs.Nodup →
          (xs.filter (fun v => !(v == u))).length + 1 = xs.length := by
        intro xs
        induction xs with
        | nil => intro h; nomatch h
        | cons x xs ih =>
          intro hmem hnd
          have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
          simp only [List.mem_cons] at hmem
          by_cases he : x = u
          · subst he
            have hself : (List.filter (fun v => !(v == x)) xs) = xs :=
              List.filter_eq_self.mpr (by intro y hy; simp; intro h; exact hx (h ▸ hy))
            simp [hself]
          · rcases hmem with h' | hmem'
            · exact absurd h'.symm he
            · have := ih hmem' hxs
              simp [he, this]
      have h := this (List.finRange 9) (List.mem_finRange u) (List.nodup_finRange 9)
      simp only [List.length_finRange] at h
      change (List.filter (fun v => !(v == u)) (List.finRange 9)).length = 8
      omega
    have hothers_nd : others.Nodup := List.filter_sublist.nodup (List.nodup_finRange 9)
    let part := partitionNbr G u others
    have hpart_len : part.1.length + part.2.length = 8 := by
      rw [partitionNbr_len, hothers_len]
    have hpart_mem := partitionNbr_mem G u others
    have hpart_nd := partitionNbr_nodup G u hothers_nd
    have hnbr_eq : part.1.length = ((List.finRange 9).filter (fun v => G.adj u v)).length := by
      have : part.1 = (List.finRange 9).filter (fun v => G.adj u v) := by
        have haux : ∀ xs : List (Fin 9),
            (partitionNbr G u (xs.filter (fun v => !(v == u)))).1 =
            xs.filter (fun v => G.adj u v) := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x xs ih =>
            by_cases he : x = u
            · subst he; simp [G.irrefl x, ih]
            · simp only [List.filter_cons]
              rw [ite_eq_left (by simp [he])]
              unfold partitionNbr
              cases ha : G.adj u x <;> simp [ih]
        exact haux (List.finRange 9)
      rw [this]
    have hle3 : part.1.length ≤ 3 := by
      apply Classical.byContradiction
      intro hgt
      have hge4 : 4 ≤ part.1.length := by omega
      let e : Fin 4 → Fin 9 := fun i => part.1.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt hge4⟩
      have he_inj : ∀ i j : Fin 4, i ≠ j → e i ≠ e j :=
        fun i j hij => list_nodup_get_inj hpart_nd.1
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt hge4⟩
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt hge4⟩
          (fun h => by
            have hv : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hge4⟩ : Fin part.1.length).val =
                (⟨j.val, Nat.lt_of_lt_of_le j.isLt hge4⟩ : Fin part.1.length).val :=
              congrArg Fin.val h
            exact hij (Fin.ext hv))
      have he_ne : ∀ i : Fin 4, e i ≠ u := by
        intro i
        have hm := (hpart_mem.1 (e i) (List.get_mem part.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hge4⟩)).1
        have hf := (List.mem_filter.mp hm).2
        simp at hf; exact hf
      have he_adj : ∀ i : Fin 4, G.adj u (e i) = true :=
        fun i => (hpart_mem.1 (e i) (List.get_mem part.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hge4⟩)).2
      rcases hasRamsey_2_left 4 (G.induce e) with hc | hi
      · exact hno_k3 (hasClique_of_induce_succ G u e he_inj he_ne he_adj hc)
      · exact hno_i4 (hasIndep_of_induce G e he_inj hi)
    have hle5 : part.2.length ≤ 5 := by
      apply Classical.byContradiction
      intro hgt
      have hge6 : 6 ≤ part.2.length := by omega
      let e : Fin 6 → Fin 9 := fun i => part.2.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt hge6⟩
      have he_inj : ∀ i j : Fin 6, i ≠ j → e i ≠ e j :=
        fun i j hij => list_nodup_get_inj hpart_nd.2
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt hge6⟩
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt hge6⟩
          (fun h => by
            have hv : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hge6⟩ : Fin part.2.length).val =
                (⟨j.val, Nat.lt_of_lt_of_le j.isLt hge6⟩ : Fin part.2.length).val :=
              congrArg Fin.val h
            exact hij (Fin.ext hv))
      have he_ne : ∀ i : Fin 6, e i ≠ u := by
        intro i
        have hm := (hpart_mem.2 (e i) (List.get_mem part.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hge6⟩)).1
        have hf := (List.mem_filter.mp hm).2
        simp at hf; exact hf
      have he_nadj : ∀ i : Fin 6, G.adj u (e i) = false :=
        fun i => (hpart_mem.2 (e i) (List.get_mem part.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hge6⟩)).2
      rcases hasRamsey_3_3 (G.induce e) with hc | hi
      · exact hno_k3 (hasClique_of_induce G e he_inj hc)
      · exact hno_i4 (hasIndep_of_induce_succ G u e he_inj he_ne he_nadj hi)
    omega
  have heven := sum_deg_even G
  have hsum27 : ((List.finRange 9).map (fun u =>
      ((List.finRange 9).filter (fun v => G.adj u v)).length)).sum = 27 := by
    have : (List.finRange 9).map (fun u =>
        ((List.finRange 9).filter (fun v => G.adj u v)).length) =
        (List.finRange 9).map (fun _ => 3) := by
      apply List.map_congr_left
      intro u _
      exact hdeg3 u
    rw [this]; decide
  rw [hsum27] at heven
  omega

/-- **Theorem 4 (`ramsey_3_4_exact`):** `R(3, 4) = 9`. -/
theorem ramsey_3_4_exact : HasRamsey 9 3 4 ∧ ¬HasRamsey 8 3 4 := by
  refine ⟨hasRamsey_3_4, ?_⟩
  intro h
  rcases h circ8Graph with hc | hi
  · exact no_clique_of_check3 circ8Graph circ8_no_k3 hc
  · exact hasIndep_of_no_k4_check circ8Graph circ8_no_i4 hi

/-- Upper bound `R(4, 4) <= 18` via Erdős-Szekeres `9 + 9 = 18`. -/
theorem hasRamsey_4_4 : HasRamsey 18 4 4 :=
  hasRamsey_add (by decide) hasRamsey_3_4 (hasRamsey_symm hasRamsey_3_4)

/-- Paley graph `P_17` (quadratic residues mod 17) witnessing `R(4, 4) > 17`. -/
def isQR17 (d : Nat) : Bool :=
  d == 1 || d == 2 || d == 4 || d == 8 || d == 9 || d == 13 || d == 15 || d == 16

def paley17 : SGraph 17 where
  adj u v := isQR17 ((u.val + 17 - v.val) % 17)
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

theorem paley17_no_k4 : checkNoClique paley17.adj 4 = true := by decide
theorem paley17_no_i4 : checkNoClique paley17.compl.adj 4 = true := by decide

theorem hasClique_of_no_k4_check {n : Nat} (G : SGraph n)
    (h : checkNoClique G.adj 4 = true) : ¬HasClique G 4 := by
  have h1 := hasIndep_of_no_k4_check G.compl (by rwa [SGraph.compl_compl])
  intro hc
  apply h1
  unfold HasIndep
  rwa [SGraph.compl_compl]

/-- **Theorem 5 (`ramsey_4_4_exact`):** `R(4, 4) = 18`. -/
theorem ramsey_4_4_exact : HasRamsey 18 4 4 ∧ ¬HasRamsey 17 4 4 := by
  refine ⟨hasRamsey_4_4, ?_⟩
  intro h
  rcases h paley17 with hc | hi
  · exact hasClique_of_no_k4_check paley17 paley17_no_k4 hc
  · exact hasIndep_of_no_k4_check paley17 paley17_no_i4 hi

/-- Exact `R(s, t)` corollary for `mo500021_t4`:
`R(2, 4) = 4`, `R(3, 4) = 9`, `R(4, 4) = 18`, hence
`R(3, 4) - R(2, 4) = 5 <= 9 = R(4, 4) - R(3, 4)`. -/
theorem mo500021_t4 :
    IsRamsey 4 2 4 ∧ IsRamsey 9 3 4 ∧ IsRamsey 18 4 4 ∧ (9 - 4 ≤ 18 - 9) := by
  have hmono : ∀ {n m s t : Nat}, n ≤ m → HasRamsey n s t → HasRamsey m s t := by
    intro n m s t hle hn G
    let e : Fin n → Fin m := fun i => ⟨i.val, by omega⟩
    have he_inj : ∀ i j : Fin n, i ≠ j → e i ≠ e j :=
      fun i j hij heq => hij (Fin.ext (by have := congrArg Fin.val heq; exact this))
    rcases hn (G.induce e) with hc | hi
    · exact Or.inl (hasClique_of_induce G e he_inj hc)
    · exact Or.inr (hasIndep_of_induce G e he_inj hi)
  refine ⟨ramsey_2_exact 4, ?_, ?_, by decide⟩
  · exact ⟨hasRamsey_3_4, fun m hm h => ramsey_3_4_exact.2 (hmono (by omega) h)⟩
  · exact ⟨hasRamsey_4_4, fun m hm h => ramsey_4_4_exact.2 (hmono (by omega) h)⟩

end Mathoverflow500021
