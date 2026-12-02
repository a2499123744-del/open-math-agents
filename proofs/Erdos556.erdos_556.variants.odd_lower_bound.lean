import FormalConjectures.ErdosProblems.«556»

/-!
Erdos 556 奇圈三色 Ramsey 下界精简证明：利用模与商的四块划分直接构造无单色奇圈三染色。
-/

open SimpleGraph

theorem OMA.solution : type_of% @Erdos556.erdos_556.variants.odd_lower_bound := by
  classical
  intro n hn hodd
  refine le_csInf ?_ ?_
  · let M := (n + n).choose n
    let N := (M + n).choose M
    refine ⟨N, fun c hc => ?_⟩
    let t (i : Fin 3) (S : Finset (Fin N)) : Bool :=
      decide (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (c i).Adj a b)
    have tp (i : Fin 3) {x y : Fin N} (h : x ≠ y) : t i {x, y} = true ↔ (c i).Adj x y := by
      simp only [t, decide_eq_true_eq]
      change (c i).IsClique (↑({x, y} : Finset (Fin N)) : Set (Fin N)) ↔ _
      rw [Finset.coe_pair, isClique_pair]; simp [h]
    have emb {S : Finset (Fin N)} (hS : S.card = n) (i : Fin 3)
        (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (c i).Adj x y) : (cycleGraph n).IsContained (c i) := by
      let e := (Finset.equivFinOfCardEq hS).symm
      have inj : Function.Injective fun a => (e a).1 := Subtype.val_injective.comp e.injective
      exact ⟨⟨⟨_, fun hab => h _ (e _).2 _ (e _).2 (inj.ne hab.ne)⟩, inj⟩⟩
    have pt {i : Fin 3} {b : Bool} {S : Finset (Fin N)} (h : ∀ P ⊆ S, P.card = 2 → t i P = b)
        {x y} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : (c i).Adj x y ↔ b = true := by
      rw [← tp i hne, h _ (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)
        (Finset.card_pair hne)]
    rcases Combinatorics.Diagonal.hasRamseyProperty_choose M n (t 0) Finset.univ (by simp [N]) with
      ⟨S, _, hS, h0⟩ | ⟨S, _, hS, h0⟩
    · rcases Combinatorics.Diagonal.hasRamseyProperty_choose n n (t 1) S (by rw [hS]) with
        ⟨T, hTS, hT, h1⟩ | ⟨T, _, hT, h1⟩
      · refine ⟨2, emb hT 2 fun x hx y hy hne => ?_⟩
        obtain ⟨i, hi⟩ := iSup_adj.mp (hc.1 ▸ (top_adj x y).mpr hne)
        have z0 : ¬(c 0).Adj x y := fun a => Bool.false_ne_true ((pt h0 (hTS hx) (hTS hy) hne).mp a)
        have z1 : ¬(c 1).Adj x y := fun a => Bool.false_ne_true ((pt h1 hx hy hne).mp a)
        fin_cases i
        · exact (z0 hi).elim
        · exact (z1 hi).elim
        · exact hi
      · exact ⟨1, emb hT 1 fun x hx y hy hne => (pt h1 hx hy hne).2 rfl⟩
    · exact ⟨0, emb hS 0 fun x hx y hy hne => (pt h0 hx hy hne).2 rfl⟩
  · intro N hN
    by_contra! hlt
    let q (x : Fin N) : ℕ := x.1 / (n - 1)
    have hq (x : Fin N) : q x < 4 := Nat.div_lt_of_lt_mul (by omega)
    let k (x y : Fin N) : Fin 3 :=
      if q x / 2 ≠ q y / 2 then 0 else if q x ≠ q y then 1 else 2
    have hsym (x y : Fin N) : k x y = k y x := by simp only [k, ne_comm]
    let c (i : Fin 3) : SimpleGraph (Fin N) :=
      { Adj := fun x y => x ≠ y ∧ k x y = i
        symm := ⟨fun x y h => ⟨h.1.symm, hsym x y ▸ h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have hc : (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c := by
      refine ⟨?_, fun i j hij => disjoint_iff_inf_le.mpr fun x y h => hij (h.1.2.symm.trans h.2.2)⟩
      ext x y; rw [top_adj, iSup_adj]
      exact ⟨fun h => ⟨k x y, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
    obtain ⟨i, ⟨f⟩⟩ := hN c hc
    have col {a b : Fin n} (hab : (cycleGraph n).Adj a b) : k (f a) (f b) = i :=
      (f.toHom.map_adj hab).2
    have no2 (p : Fin n → Bool) (hp : ∀ {a b}, (cycleGraph n).Adj a b → p a ≠ p b) : False := by
      have hle := (Coloring.mk p fun hab => hp hab).colorable.chromaticNumber_le
      norm_num [chromaticNumber_cycleGraph_of_odd n (by omega) hodd] at hle
    fin_cases i
    · refine no2 (fun a => decide (q (f a) / 2 = 0)) fun {a b} hab he => ?_
      have hk := col hab; have qa := hq (f a); have qb := hq (f b)
      dsimp only [k] at hk; split_ifs at hk with h1 h2
      · rw [decide_eq_decide] at he; omega
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
    · refine no2 (fun a => decide (q (f a) % 2 = 0)) fun {a b} hab he => ?_
      have hk := col hab; have qa := hq (f a); have qb := hq (f b)
      dsimp only [k] at hk; split_ifs at hk with h1 h2
      · exact absurd hk (by decide)
      · rw [decide_eq_decide] at he; omega
      · exact absurd hk (by decide)
    · have eq_edge {a b : Fin n} (hab : (cycleGraph n).Adj a b) : q (f a) = q (f b) := by
        have hk := col hab; dsimp only [k] at hk
        split_ifs at hk with h1 h2
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
        · exact not_ne_iff.mp h2
      have eq_walk {a b : Fin n} (w : (cycleGraph n).Walk a b) : q (f a) = q (f b) := by
        induction w with
        | nil => rfl
        | cons h _ ih => exact (eq_edge h).trans ih
      have r_inj : Function.Injective fun a : Fin n =>
          (⟨(f a).1 % (n - 1), Nat.mod_lt _ (by omega)⟩ : Fin (n - 1)) := by
        intro a b hr
        have hmod : (f a).1 % (n - 1) = (f b).1 % (n - 1) := congrArg Fin.val hr
        have hdiv : (f a).1 / (n - 1) = (f b).1 / (n - 1) :=
          Nonempty.elim (cycleGraph_preconnected a b) eq_walk
        have hval : (f a).1 = (f b).1 := by
          rw [← Nat.div_add_mod (f a).1 (n - 1), ← Nat.div_add_mod (f b).1 (n - 1), hdiv, hmod]
        exact f.injective (Fin.ext hval)
      have hcard := Fintype.card_le_of_injective _ r_inj
      simp only [Fintype.card_fin] at hcard; omega
