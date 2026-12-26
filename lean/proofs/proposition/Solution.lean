import Target

private lemma weissEdges_len : weissEdges.length = 16 := rfl

private def edgeAt (i : Fin 16) : Fin 8 × Fin 8 :=
  weissEdges[i]'(by rw [weissEdges_len]; exact i.isLt)

private lemma weissEdges_ne : ∀ i : Fin 16, (edgeAt i).1 ≠ (edgeAt i).2 := by decide

private lemma weissEdges_unique :
    ∀ i j : Fin 16,
      (edgeAt i = edgeAt j ∨ ((edgeAt i).1 = (edgeAt j).2 ∧ (edgeAt i).2 = (edgeAt j).1)) →
      i = j := by decide

private def graphOf (E : Finset (Fin 16)) : SimpleGraph (Fin 8) where
  Adj x y := ∃ i ∈ E, edgeAt i = (x, y) ∨ edgeAt i = (y, x)
  symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  loopless := ⟨fun x ⟨i, _, h⟩ => by
    rcases h with h | h
    · exact weissEdges_ne i (by rw [show (edgeAt i).1 = x from congrArg Prod.fst h,
                                     show (edgeAt i).2 = x from congrArg Prod.snd h])
    · exact weissEdges_ne i (by rw [show (edgeAt i).1 = x from congrArg Prod.fst h,
                                     show (edgeAt i).2 = x from congrArg Prod.snd h])⟩

private lemma graphOf_le (E : Finset (Fin 16)) : graphOf E ≤ weissExample := by
  intro x y ⟨i, _, h⟩
  have hmem : edgeAt i ∈ weissEdges := List.getElem_mem _
  refine ⟨?_, ?_⟩
  · intro hxy
    subst hxy
    exact (graphOf E).loopless.irrefl x ⟨i, by assumption, h⟩
  · rcases h with h | h
    · left; change (x, y) ∈ weissEdges; rwa [← h]
    · right; change (y, x) ∈ weissEdges; rwa [← h]

private lemma graphOf_injective : Function.Injective graphOf := by
  intro E₁ E₂ hEq
  ext i
  constructor <;> intro hi
  · have hadj : (graphOf E₁).Adj (edgeAt i).1 (edgeAt i).2 := ⟨i, hi, Or.inl Prod.mk.eta⟩
    rw [hEq] at hadj
    rcases hadj with ⟨j, hj, h⟩
    have hij : i = j := weissEdges_unique i j (by
      rcases h with h | h
      · left; exact h.symm
      · right; exact ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
    rwa [hij]
  · have hadj : (graphOf E₂).Adj (edgeAt i).1 (edgeAt i).2 := ⟨i, hi, Or.inl Prod.mk.eta⟩
    rw [← hEq] at hadj
    rcases hadj with ⟨j, hj, h⟩
    have hij : i = j := weissEdges_unique i j (by
      rcases h with h | h
      · left; exact h.symm
      · right; exact ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩)
    rwa [hij]

private lemma graphOf_surj (H : SimpleGraph (Fin 8)) (hH : H ≤ weissExample) :
    ∃ E : Finset (Fin 16), graphOf E = H := by
  classical
  refine ⟨Finset.univ.filter (fun i : Fin 16 => H.Adj (edgeAt i).1 (edgeAt i).2), ?_⟩
  ext x y
  constructor
  · rintro ⟨i, hi, h⟩
    have hadj : H.Adj (edgeAt i).1 (edgeAt i).2 := (Finset.mem_filter.mp hi).2
    rcases h with h | h
    · have h1 : (edgeAt i).1 = x := congrArg Prod.fst h
      have h2 : (edgeAt i).2 = y := congrArg Prod.snd h
      rwa [h1, h2] at hadj
    · have h1 : (edgeAt i).1 = y := congrArg Prod.fst h
      have h2 : (edgeAt i).2 = x := congrArg Prod.snd h
      rw [h1, h2] at hadj
      exact hadj.symm
  · intro hxy
    have hW := hH hxy
    rcases hW.2 with hmem | hmem
    · rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
      let i : Fin 16 := ⟨k, by rw [← weissEdges_len]; exact hk⟩
      have hi : edgeAt i = (x, y) := hget
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inl hi⟩
      rw [show (edgeAt i).1 = x from congrArg Prod.fst hi,
          show (edgeAt i).2 = y from congrArg Prod.snd hi]
      exact hxy
    · rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
      let i : Fin 16 := ⟨k, by rw [← weissEdges_len]; exact hk⟩
      have hi : edgeAt i = (y, x) := hget
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inr hi⟩
      rw [show (edgeAt i).1 = y from congrArg Prod.fst hi,
          show (edgeAt i).2 = x from congrArg Prod.snd hi]
      exact hxy.symm

private lemma weissSpanning_ncard : (weissSpanning weissExample).ncard = 2 ^ 16 := by
  have hEq : weissSpanning weissExample = graphOf '' (Set.univ : Set (Finset (Fin 16))) := by
    ext H
    simp only [weissSpanning, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun h => graphOf_surj H h, fun ⟨E, hE⟩ => hE ▸ graphOf_le E⟩
  rw [hEq, Set.ncard_image_of_injective _ graphOf_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_finset, Fintype.card_fin]

private def edgesIn (S : Finset (Fin 8)) : Finset (Fin 16) :=
  Finset.univ.filter (fun i : Fin 16 => (edgeAt i).1 ∈ S ∧ (edgeAt i).2 ∈ S)

private def isConnOn (S : Finset (Fin 8)) (E : Finset (Fin 16)) : Prop :=
  ∀ u ∈ S, (graphOf E).Reachable 0 u

private noncomputable def connSet (S : Finset (Fin 8)) : Finset (Finset (Fin 16)) := by
  classical
  exact (edgesIn S).powerset.filter (fun E => isConnOn S E)

private lemma weissConnectedSpanning_ncard :
    (weissConnectedSpanning weissExample).ncard = (connSet Finset.univ).card := by
  classical
  have hEq : weissConnectedSpanning weissExample =
      graphOf '' ((connSet Finset.univ : Finset (Finset (Fin 16))) : Set (Finset (Fin 16))) := by
    ext H
    simp only [weissConnectedSpanning, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, connSet,
               Finset.mem_filter, Finset.mem_powerset, edgesIn, Finset.mem_univ, and_self,
               Finset.filter_true, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hle, hconn⟩
      rcases graphOf_surj H hle with ⟨E, rfl⟩
      exact ⟨E, fun u _ => hconn 0 u, rfl⟩
    · rintro ⟨E, hconn, rfl⟩
      refine ⟨graphOf_le E, ⟨fun u v => ?_⟩⟩
      exact (hconn u (Finset.mem_univ u)).symm.trans (hconn v (Finset.mem_univ v))
  rw [hEq, Set.ncard_image_of_injective _ graphOf_injective, Set.ncard_coe_finset]

private lemma graphOf_mono {E₁ E₂ : Finset (Fin 16)} (h : E₁ ⊆ E₂) :
    graphOf E₁ ≤ graphOf E₂ := by
  intro x y ⟨i, hi, hxy⟩
  exact ⟨i, h hi, hxy⟩

private lemma walk_stays_in_union {E₁ E₂ : Finset (Fin 16)} {S T : Finset (Fin 8)}
    (hE₁ : E₁ ⊆ edgesIn T) (hE₂ : E₂ ⊆ edgesIn (S \ T))
    {u v : Fin 8} (hu : u ∈ T) (w : (graphOf (E₁ ∪ E₂)).Walk u v) :
    v ∈ T := by
  induction w with
  | nil => exact hu
  | @cons a b c hadj _ ih =>
    rcases hadj with ⟨i, hi, hxy⟩
    have hb : b ∈ T := by
      rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · have hT := (Finset.mem_filter.mp (hE₁ hi₁)).2
        rcases hxy with hxy | hxy
        · rw [hxy] at hT; exact hT.2
        · rw [hxy] at hT; exact hT.1
      · have hST := (Finset.mem_filter.mp (hE₂ hi₂)).2
        have haNot : a ∉ T := by
          rcases hxy with hxy | hxy
          · rw [hxy] at hST; exact (Finset.mem_sdiff.mp hST.1).2
          · rw [hxy] at hST; exact (Finset.mem_sdiff.mp hST.2).2
        exact absurd hu haNot
    exact ih hb

private lemma walk_lift_to_inter {E : Finset (Fin 16)} {S T : Finset (Fin 8)}
    (hE : E ⊆ edgesIn S)
    (hT : ∀ v ∈ S, v ∈ T ↔ (graphOf E).Reachable 0 v)
    {u v : Fin 8} (hu : u ∈ S) (huR : (graphOf E).Reachable 0 u)
    (w : (graphOf E).Walk u v) :
    (graphOf (E ∩ edgesIn T)).Reachable u v := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj _ ih =>
    rcases hadj with ⟨i, hi, hxy⟩
    have hiS := (Finset.mem_filter.mp (hE hi)).2
    have hbS : b ∈ S := by
      rcases hxy with hxy | hxy
      · rw [hxy] at hiS; exact hiS.2
      · rw [hxy] at hiS; exact hiS.1
    have hbR : (graphOf E).Reachable 0 b := huR.trans ⟨SimpleGraph.Walk.cons ⟨i, hi, hxy⟩ .nil⟩
    have haT : a ∈ T := (hT a hu).mpr huR
    have hbT : b ∈ T := (hT b hbS).mpr hbR
    have hiT : i ∈ edgesIn T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hxy with hxy | hxy
      · rw [hxy]; exact ⟨haT, hbT⟩
      · rw [hxy]; exact ⟨hbT, haT⟩
    have hadj' : (graphOf (E ∩ edgesIn T)).Adj a b :=
      ⟨i, Finset.mem_inter.mpr ⟨hi, hiT⟩, hxy⟩
    exact (SimpleGraph.Adj.reachable hadj').trans (ih hbS hbR)

private lemma edgesIn_mono {A B : Finset (Fin 8)} (h : A ⊆ B) : edgesIn A ⊆ edgesIn B := by
  intro i hi
  simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨h hi.1, h hi.2⟩

private lemma dp_identity (S : Finset (Fin 8)) (h0 : (0 : Fin 8) ∈ S) :
    ∑ T ∈ S.powerset.filter (fun T => (0 : Fin 8) ∈ T),
      (connSet T).card * 2 ^ (edgesIn (S \ T)).card =
    2 ^ (edgesIn S).card := by
  classical
  let comp0 : Finset (Fin 16) → Finset (Fin 8) :=
    fun E => S.filter (fun v => (graphOf E).Reachable 0 v)
  have hpart : (edgesIn S).powerset =
      (S.powerset.filter (fun T => (0 : Fin 8) ∈ T)).biUnion
        (fun T => ((connSet T) ×ˢ (edgesIn (S \ T)).powerset).image (fun p => p.1 ∪ p.2)) := by
    ext E
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
               Finset.mem_product, Prod.exists]
    constructor
    · intro hES
      refine ⟨comp0 E, ⟨Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨h0, SimpleGraph.Reachable.refl 0⟩⟩,
              E ∩ edgesIn (comp0 E), E ∩ edgesIn (S \ comp0 E), ⟨?_, ?_⟩, ?_⟩
      · simp only [connSet, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.inter_subset_right, fun u hu => ?_⟩
        have huR : (graphOf E).Reachable 0 u := (Finset.mem_filter.mp hu).2
        rcases huR with ⟨w⟩
        exact walk_lift_to_inter hES (fun v hv => by simp [comp0, hv]) h0 (SimpleGraph.Reachable.refl 0) w
      · exact Finset.inter_subset_right
      · ext i
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi
          have hiS := (Finset.mem_filter.mp (hES hi)).2
          have hadj : (graphOf E).Adj (edgeAt i).1 (edgeAt i).2 := ⟨i, hi, Or.inl Prod.mk.eta⟩
          by_cases h1 : (graphOf E).Reachable 0 (edgeAt i).1
          · left
            refine ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨hiS.1, h1⟩,
              Finset.mem_filter.mpr ⟨hiS.2, h1.trans hadj.reachable⟩⟩⟩
          · right
            have h2 : ¬ (graphOf E).Reachable 0 (edgeAt i).2 :=
              fun hr => h1 (hr.trans hadj.symm.reachable)
            refine ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_sdiff.mpr ⟨hiS.1, fun hm => h1 (Finset.mem_filter.mp hm).2⟩,
              Finset.mem_sdiff.mpr ⟨hiS.2, fun hm => h2 (Finset.mem_filter.mp hm).2⟩⟩⟩
    · rintro ⟨T, ⟨hTS, _⟩, E₁, E₂, ⟨hE₁, hE₂⟩, rfl⟩
      simp only [connSet, Finset.mem_filter, Finset.mem_powerset] at hE₁
      exact Finset.union_subset (hE₁.1.trans (edgesIn_mono hTS))
        (hE₂.trans (edgesIn_mono Finset.sdiff_subset))
  have hcomp_eq : ∀ T ∈ S.powerset.filter (fun T => (0 : Fin 8) ∈ T),
      ∀ E₁ ∈ connSet T, ∀ E₂ ∈ (edgesIn (S \ T)).powerset,
      comp0 (E₁ ∪ E₂) = T := by
    intro T hT E₁ hE₁ E₂ hE₂
    have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have h0T : (0 : Fin 8) ∈ T := (Finset.mem_filter.mp hT).2
    simp only [connSet, Finset.mem_filter, Finset.mem_powerset] at hE₁
    rw [Finset.mem_powerset] at hE₂
    ext v
    simp only [comp0, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨w⟩⟩
      exact walk_stays_in_union hE₁.1 hE₂ h0T w
    · intro hvT
      refine ⟨hTS hvT, ?_⟩
      exact (hE₁.2 v hvT).mono (graphOf_mono Finset.subset_union_left)
  have hdisj : Set.PairwiseDisjoint
      ((S.powerset.filter (fun T => (0 : Fin 8) ∈ T)) : Set (Finset (Fin 8)))
      (fun T => ((connSet T) ×ˢ (edgesIn (S \ T)).powerset).image (fun p => p.1 ∪ p.2)) := by
    intro T₁ hT₁ T₂ hT₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro E hE₁ hE₂
    rcases Finset.mem_image.mp hE₁ with ⟨⟨A₁, B₁⟩, hAB₁, rfl⟩
    rcases Finset.mem_image.mp hE₂ with ⟨⟨A₂, B₂⟩, hAB₂, hEq⟩
    rw [Finset.mem_product] at hAB₁ hAB₂
    dsimp only at hEq
    have h1 := hcomp_eq T₁ hT₁ A₁ hAB₁.1 B₁ hAB₁.2
    have h2 := hcomp_eq T₂ hT₂ A₂ hAB₂.1 B₂ hAB₂.2
    rw [← hEq] at h1
    exact hne (h1.symm.trans h2)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_powerset, Finset.card_biUnion hdisj] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hinj : Set.InjOn (fun p : Finset (Fin 16) × Finset (Fin 16) => p.1 ∪ p.2)
      ((((connSet T) ×ˢ (edgesIn (S \ T)).powerset) : Finset _) : Set _) := by
    rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ hEq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    dsimp only at h₁ h₂ hEq
    have hA₁ : A₁ ⊆ edgesIn T := Finset.mem_powerset.mp (Finset.mem_filter.mp h₁.1).1
    have hA₂ : A₂ ⊆ edgesIn T := Finset.mem_powerset.mp (Finset.mem_filter.mp h₂.1).1
    have hB₁ : B₁ ⊆ edgesIn (S \ T) := Finset.mem_powerset.mp h₁.2
    have hB₂ : B₂ ⊆ edgesIn (S \ T) := Finset.mem_powerset.mp h₂.2
    have hdisjE : Disjoint (edgesIn T) (edgesIn (S \ T)) := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have h1 := (Finset.mem_filter.mp hi₁).2.1
      have h2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi₂).2.1).2
      exact h2 h1
    have hA : A₁ = A₂ := by
      have := congrArg (· ∩ edgesIn T) hEq
      simp only [Finset.union_inter_distrib_right,
                 Finset.inter_eq_left.mpr hA₁, Finset.inter_eq_left.mpr hA₂,
                 Finset.disjoint_iff_inter_eq_empty.mp (hdisjE.symm.mono_left hB₁),
                 Finset.disjoint_iff_inter_eq_empty.mp (hdisjE.symm.mono_left hB₂), Finset.union_empty] at this
      exact this
    have hB : B₁ = B₂ := by
      have := congrArg (· ∩ edgesIn (S \ T)) hEq
      simp only [Finset.union_inter_distrib_right,
                 Finset.inter_eq_left.mpr hB₁, Finset.inter_eq_left.mpr hB₂,
                 Finset.disjoint_iff_inter_eq_empty.mp (hdisjE.mono_left hA₁),
                 Finset.disjoint_iff_inter_eq_empty.mp (hdisjE.mono_left hA₂), Finset.empty_union] at this
      exact this
    exact Prod.ext hA hB
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_powerset]

private def maskBits (m : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter (fun v : Fin 8 => m.testBit v.val)

private def subMasksAux : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | k + 1, m =>
    let rest := subMasksAux k (m / 2)
    if m % 2 = 1 then
      rest.map (2 * ·) ++ rest.map (fun x => 2 * x + 1)
    else
      rest.map (2 * ·)

private lemma subMasksAux_nodup (k m : ℕ) : (subMasksAux k m).Nodup := by
  induction k generalizing m with
  | zero => simp [subMasksAux]
  | succ k ih =>
    simp only [subMasksAux]
    split_ifs
    · refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · exact (ih (m / 2)).map (fun a b h => by omega)
      · exact (ih (m / 2)).map (fun a b h => by omega)
      · intro a ha b hb hab
        rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
        omega
    · exact (ih (m / 2)).map (fun a b h => by omega)

private lemma mem_subMasksAux (k m s : ℕ) :
    s ∈ subMasksAux k m ↔
      s < 2 ^ k ∧ ∀ i : ℕ, i < k → s.testBit i = true → m.testBit i = true := by
  induction k generalizing m s with
  | zero =>
    simp [subMasksAux]
  | succ k ih =>
    simp only [subMasksAux]
    split_ifs with hm
    · simp only [List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨x, ⟨hxlt, hxb⟩, rfl⟩ | ⟨x, ⟨hxlt, hxb⟩, rfl⟩)
        · refine ⟨by rw [pow_succ']; omega, fun i hi hbit => ?_⟩
          cases i with
          | zero => simp [Nat.testBit_zero] at hbit
          | succ j =>
            rw [Nat.testBit_succ, Nat.mul_div_right _ (by omega)] at hbit
            rw [Nat.testBit_succ]
            exact hxb j (by omega) hbit
        · refine ⟨by rw [pow_succ']; omega, fun i hi hbit => ?_⟩
          cases i with
          | zero => simp [Nat.testBit_zero, hm]
          | succ j =>
            rw [Nat.testBit_succ, show (2 * x + 1) / 2 = x by omega] at hbit
            rw [Nat.testBit_succ]
            exact hxb j (by omega) hbit
      · rintro ⟨hslt, hsb⟩
        have hdiv : s / 2 < 2 ^ k := by rw [pow_succ'] at hslt; omega
        have hbits : ∀ j < k, (s / 2).testBit j = true → (m / 2).testBit j = true := by
          intro j hj hbit
          have := hsb (j + 1) (by omega) (by rw [Nat.testBit_succ]; exact hbit)
          rwa [Nat.testBit_succ] at this
        rcases Nat.mod_two_eq_zero_or_one s with hs0 | hs1
        · left; exact ⟨s / 2, ⟨hdiv, hbits⟩, by omega⟩
        · right; exact ⟨s / 2, ⟨hdiv, hbits⟩, by omega⟩
    · simp only [List.mem_map, ih]
      constructor
      · rintro ⟨x, ⟨hxlt, hxb⟩, rfl⟩
        refine ⟨by rw [pow_succ']; omega, fun i hi hbit => ?_⟩
        cases i with
        | zero => simp [Nat.testBit_zero] at hbit
        | succ j =>
          rw [Nat.testBit_succ, Nat.mul_div_right _ (by omega)] at hbit
          rw [Nat.testBit_succ]
          exact hxb j (by omega) hbit
      · rintro ⟨hslt, hsb⟩
        have hs0 : s % 2 = 0 := by
          by_contra hne
          have hs1 : s % 2 = 1 := by omega
          have := hsb 0 (by omega) (by simp [Nat.testBit_zero, hs1])
          simp [Nat.testBit_zero] at this
          omega
        refine ⟨s / 2, ⟨by rw [pow_succ'] at hslt; omega, fun j hj hbit => ?_⟩, by omega⟩
        have := hsb (j + 1) (by omega) (by rw [Nat.testBit_succ]; exact hbit)
        rwa [Nat.testBit_succ] at this

private def toMaskAux : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => (if f 0 then 1 else 0) + 2 * toMaskAux k (fun i => f (i + 1))

private lemma toMaskAux_lt (k : ℕ) (f : ℕ → Bool) : toMaskAux k f < 2 ^ k := by
  induction k generalizing f with
  | zero => simp [toMaskAux]
  | succ k ih =>
    simp only [toMaskAux]
    have := ih (fun i => f (i + 1))
    rw [pow_succ']
    split_ifs <;> omega

private lemma toMaskAux_testBit (k : ℕ) (f : ℕ → Bool) (i : ℕ) (hi : i < k) :
    (toMaskAux k f).testBit i = f i := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    simp only [toMaskAux]
    cases i with
    | zero =>
      cases hf : f 0 <;> simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * toMaskAux k (fun i => f (i + 1))) / 2 =
          toMaskAux k (fun i => f (i + 1)) := by split_ifs <;> omega
      rw [hdiv]
      exact ih (fun i => f (i + 1)) j (by omega)

private lemma testBit_false_of_lt_pow {a i : ℕ} (h : a < 2 ^ i) : a.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  rfl

private lemma maskBits_eq_iff {a b : ℕ} (ha : a < 256) (hb : b < 256) :
    maskBits a = maskBits b ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have hmem := Finset.ext_iff.mp h ⟨i, hi⟩
      simp only [maskBits, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Bool.eq_iff_iff.mpr hmem
    · have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [testBit_false_of_lt_pow (lt_of_lt_of_le ha hpow),
          testBit_false_of_lt_pow (lt_of_lt_of_le hb hpow)]
  · rintro rfl; rfl

private lemma maskBits_sdiff {m s : ℕ} (hm : m < 256) (hs : s < 256)
    (hsub : ∀ i < 8, s.testBit i = true → m.testBit i = true) :
    maskBits m \ maskBits s = maskBits (m - s) := by
  have hAux : ∀ k a b : ℕ, a < 2 ^ k → b < 2 ^ k →
      (∀ i < k, b.testBit i = true → a.testBit i = true) →
      b ≤ a ∧ ∀ i < k, (a - b).testBit i = (a.testBit i && !b.testBit i) := by
    intro k
    induction k with
    | zero =>
      intro a b ha hb _
      have : a = 0 := by omega
      have : b = 0 := by omega
      subst_vars; exact ⟨le_rfl, fun i hi => by omega⟩
    | succ k ih =>
      intro a b ha hb hle
      have ha' : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
      have hb' : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
      have hle' : ∀ j < k, (b / 2).testBit j = true → (a / 2).testBit j = true := by
        intro j hj hbit
        have := hle (j + 1) (by omega) (by rw [Nat.testBit_succ]; exact hbit)
        rwa [Nat.testBit_succ] at this
      obtain ⟨hdiv_le, hdiv_bit⟩ := ih (a / 2) (b / 2) ha' hb' hle'
      have hmod_le : b % 2 ≤ a % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
        · omega
        · have := hle 0 (by omega) (by simp [Nat.testBit_zero, hb1])
          simp [Nat.testBit_zero] at this
          omega
      refine ⟨by omega, fun i hi => ?_⟩
      cases i with
      | zero =>
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
        · have hsub0 : (a - b) % 2 = 0 := by omega
          simp [Nat.testBit_zero, ha0, hb0, hsub0]
        · omega
        · have hsub1 : (a - b) % 2 = 1 := by omega
          simp [Nat.testBit_zero, ha1, hb0, hsub1]
        · have hsub0 : (a - b) % 2 = 0 := by omega
          simp [Nat.testBit_zero, ha1, hb1, hsub0]
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hsub_div : (a - b) / 2 = a / 2 - b / 2 := by omega
        rw [hsub_div]
        exact hdiv_bit j (by omega)
  obtain ⟨_, hbit⟩ := hAux 8 m s hm hs hsub
  ext v
  simp only [Finset.mem_sdiff, maskBits, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hbit v.val v.isLt]
  cases m.testBit v.val <;> cases s.testBit v.val <;> simp

private def oddSubMasks (k : ℕ) : List ℕ :=
  (subMasksAux 7 k).map (fun x => 2 * x + 1)

private lemma oddSubMasks_nodup (k : ℕ) : (oddSubMasks k).Nodup :=
  (subMasksAux_nodup 7 k).map (fun a b h => by omega)

private lemma mem_oddSubMasks (k s : ℕ) :
    s ∈ oddSubMasks k ↔
      s < 256 ∧ s % 2 = 1 ∧ ∀ i < 8, s.testBit i = true → (2 * k + 1).testBit i = true := by
  simp only [oddSubMasks, List.mem_map, mem_subMasksAux]
  constructor
  · rintro ⟨x, ⟨hxlt, hxb⟩, rfl⟩
    refine ⟨by omega, by omega, fun i hi hbit => ?_⟩
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ, show (2 * x + 1) / 2 = x by omega] at hbit
      rw [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega]
      exact hxb j (by omega) hbit
  · rintro ⟨hslt, hs1, hsb⟩
    refine ⟨s / 2, ⟨by omega, fun j hj hbit => ?_⟩, by omega⟩
    have := hsb (j + 1) (by omega) (by rw [Nat.testBit_succ]; exact hbit)
    rwa [Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega] at this

private inductive BTree
  | leaf (v : ℕ)
  | node (l r : BTree)

private def BTree.get : BTree → ℕ → ℕ
  | .leaf v, _ => v
  | .node l r, idx => if idx % 2 == 1 then r.get (idx / 2) else l.get (idx / 2)

private def eTree : BTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 1))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 1)))) (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 0) (.leaf 2))) (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 0) (.leaf 2))))) (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 3))) (.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 2) (.leaf 4)))) (.node (.node (.node (.leaf 1) (.leaf 3)) (.node (.leaf 2) (.leaf 5))) (.node (.node (.leaf 2) (.leaf 4)) (.node (.leaf 3) (.leaf 6)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 1))) (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 1) (.leaf 2)))) (.node (.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 1) (.leaf 3))) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 2) (.leaf 4))))) (.node (.node (.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 2) (.leaf 4))) (.node (.node (.leaf 3) (.leaf 4)) (.node (.leaf 4) (.leaf 6)))) (.node (.node (.node (.leaf 3) (.leaf 5)) (.node (.leaf 4) (.leaf 7))) (.node (.node (.leaf 5) (.leaf 7)) (.node (.leaf 6) (.leaf 9))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 1))) (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 1) (.leaf 2)))) (.node (.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 1) (.leaf 3))) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 2) (.leaf 4))))) (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 3))) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 3) (.leaf 5)))) (.node (.node (.node (.leaf 2) (.leaf 4)) (.node (.leaf 3) (.leaf 6))) (.node (.node (.leaf 4) (.leaf 6)) (.node (.leaf 5) (.leaf 8)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 1) (.leaf 2))) (.node (.node (.leaf 3) (.leaf 3)) (.node (.leaf 3) (.leaf 4)))) (.node (.node (.node (.leaf 3) (.leaf 4)) (.node (.leaf 3) (.leaf 5))) (.node (.node (.leaf 5) (.leaf 6)) (.node (.leaf 5) (.leaf 7))))) (.node (.node (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 3) (.leaf 5))) (.node (.node (.leaf 5) (.leaf 6)) (.node (.leaf 6) (.leaf 8)))) (.node (.node (.node (.leaf 5) (.leaf 7)) (.node (.leaf 6) (.leaf 9))) (.node (.node (.leaf 8) (.leaf 10)) (.node (.leaf 9) (.leaf 12)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 1) (.leaf 2))) (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 2) (.leaf 3)))) (.node (.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 2) (.leaf 4))) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 3) (.leaf 5))))) (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 4))) (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 4) (.leaf 6)))) (.node (.node (.node (.leaf 2) (.leaf 4)) (.node (.leaf 4) (.leaf 7))) (.node (.node (.leaf 4) (.leaf 6)) (.node (.leaf 6) (.leaf 9)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 1) (.leaf 2))) (.node (.node (.leaf 2) (.leaf 2)) (.node (.leaf 3) (.leaf 4)))) (.node (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 3) (.leaf 5))) (.node (.node (.leaf 4) (.leaf 5)) (.node (.leaf 5) (.leaf 7))))) (.node (.node (.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 5))) (.node (.node (.leaf 4) (.leaf 5)) (.node (.leaf 6) (.leaf 8)))) (.node (.node (.node (.leaf 4) (.leaf 6)) (.node (.leaf 6) (.leaf 9))) (.node (.node (.leaf 7) (.leaf 9)) (.node (.leaf 9) (.leaf 12))))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 2) (.leaf 3))) (.node (.node (.leaf 3) (.leaf 3)) (.node (.leaf 4) (.leaf 5)))) (.node (.node (.node (.leaf 3) (.leaf 4)) (.node (.leaf 4) (.leaf 6))) (.node (.node (.leaf 5) (.leaf 6)) (.node (.leaf 6) (.leaf 8))))) (.node (.node (.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 5))) (.node (.node (.leaf 4) (.leaf 5)) (.node (.leaf 6) (.leaf 8)))) (.node (.node (.node (.leaf 4) (.leaf 6)) (.node (.leaf 6) (.leaf 9))) (.node (.node (.leaf 7) (.leaf 9)) (.node (.leaf 9) (.leaf 12)))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 2)) (.node (.leaf 3) (.leaf 4))) (.node (.node (.leaf 5) (.leaf 5)) (.node (.leaf 6) (.leaf 7)))) (.node (.node (.node (.leaf 5) (.leaf 6)) (.node (.leaf 6) (.leaf 8))) (.node (.node (.leaf 8) (.leaf 9)) (.node (.leaf 9) (.leaf 11))))) (.node (.node (.node (.node (.leaf 3) (.leaf 4)) (.node (.leaf 5) (.leaf 7))) (.node (.node (.leaf 7) (.leaf 8)) (.node (.leaf 9) (.leaf 11)))) (.node (.node (.node (.leaf 7) (.leaf 9)) (.node (.leaf 9) (.leaf 12))) (.node (.node (.leaf 11) (.leaf 13)) (.node (.leaf 13) (.leaf 16)))))))))

private def cTree : BTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 1) (.leaf 1))) (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 1) (.leaf 1)))) (.node (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 1) (.leaf 5))) (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 1) (.leaf 5))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 1) (.leaf 4))) (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 5) (.leaf 18)))) (.node (.node (.node (.leaf 1) (.leaf 4)) (.node (.leaf 5) (.leaf 52))) (.node (.node (.leaf 5) (.leaf 18)) (.node (.leaf 19) (.leaf 186)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 1) (.leaf 1)))) (.node (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 1) (.leaf 5))) (.node (.node (.leaf 5) (.leaf 5)) (.node (.leaf 5) (.leaf 23))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 1) (.leaf 4))) (.node (.node (.leaf 4) (.leaf 4)) (.node (.leaf 18) (.leaf 64)))) (.node (.node (.node (.leaf 4) (.leaf 14)) (.node (.leaf 18) (.leaf 172))) (.node (.node (.leaf 52) (.leaf 172)) (.node (.leaf 186) (.leaf 1678))))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 1) (.leaf 1))) (.node (.node (.leaf 4) (.leaf 0)) (.node (.leaf 4) (.leaf 4)))) (.node (.node (.node (.leaf 4) (.leaf 4)) (.node (.leaf 4) (.leaf 18))) (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 62))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 1) (.leaf 4))) (.node (.node (.leaf 4) (.leaf 4)) (.node (.leaf 18) (.leaf 64)))) (.node (.node (.node (.leaf 4) (.leaf 16)) (.node (.leaf 18) (.leaf 180))) (.node (.node (.leaf 52) (.leaf 180)) (.node (.leaf 186) (.leaf 1710)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 1) (.leaf 1))) (.node (.node (.leaf 14) (.leaf 0)) (.node (.leaf 14) (.leaf 14)))) (.node (.node (.node (.leaf 14) (.leaf 14)) (.node (.leaf 14) (.leaf 62))) (.node (.node (.leaf 134) (.leaf 134)) (.node (.leaf 134) (.leaf 574))))) (.node (.node (.node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 6) (.leaf 22))) (.node (.node (.leaf 48) (.leaf 48)) (.node (.leaf 182) (.leaf 632)))) (.node (.node (.node (.leaf 48) (.leaf 164)) (.node (.leaf 182) (.leaf 1654))) (.node (.node (.leaf 1134) (.leaf 3656)) (.node (.leaf 3790) (.leaf 32768))))))))

private def eVal (m : ℕ) : ℕ := eTree.get m
private def cVal (k : ℕ) : ℕ := cTree.get k

private def pow2Fast : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | 14 => 16384 | 15 => 32768 | 16 => 65536 | n => 2 ^ n

private lemma pow2Fast_eq (n : ℕ) : pow2Fast n = 2 ^ n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => rfl
  | n + 17 => rfl

private def bitAt (m i : ℕ) : Bool := (m / pow2Fast i) % 2 == 1

private lemma bitAt_eq (m i : ℕ) : bitAt m i = m.testBit i := by
  simp only [bitAt, pow2Fast_eq, Nat.testBit_eq_decide_div_mod_eq]
  cases h : (m / 2 ^ i) % 2 == 1 <;> simp_all

private def allRange : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allRange d lo f && allRange d (lo + pow2Fast d) f

private lemma allRange_true (d lo : ℕ) (f : ℕ → Bool)
    (h : allRange d lo f = true) (x : ℕ) (hlo : lo ≤ x) (hhi : x < lo + 2 ^ d) :
    f x = true := by
  induction d generalizing lo with
  | zero =>
    have : x = lo := by omega
    subst this; exact h
  | succ d ih =>
    simp only [allRange, pow2Fast_eq, Bool.and_eq_true] at h
    by_cases hx : x < lo + 2 ^ d
    · exact ih lo h.1 hlo hx
    · exact ih (lo + 2 ^ d) h.2 (by omega) (by rw [pow_succ'] at hhi; omega)

private def eCheckFn (m : ℕ) : Bool :=
  eVal m == (weissEdges.filter fun p => bitAt m p.1.val && bitAt m p.2.val).length

private lemma eVal_eq (m : ℕ) (hm : m < 256) :
    eVal m = (weissEdges.filter fun p => m.testBit p.1.val && m.testBit p.2.val).length := by
  have hall : allRange 8 0 eCheckFn = true := rfl
  have heq := beq_iff_eq.mp (allRange_true 8 0 eCheckFn hall m (Nat.zero_le m) hm)
  rw [heq]
  congr 1
  refine List.filter_congr fun p _ => ?_
  rw [bitAt_eq, bitAt_eq]

private lemma edgesIn_card_eq (m : ℕ) (hm : m < 256) :
    (edgesIn (maskBits m)).card = eVal m := by
  rw [eVal_eq m hm]
  have hnodup : ((List.finRange 16).filter fun i : Fin 16 =>
      m.testBit (edgeAt i).1.val && m.testBit (edgeAt i).2.val).Nodup :=
    (List.nodup_finRange 16).filter _
  have hset : edgesIn (maskBits m) =
      ((List.finRange 16).filter fun i : Fin 16 =>
        m.testBit (edgeAt i).1.val && m.testBit (edgeAt i).2.val).toFinset := by
    ext i
    simp only [edgesIn, maskBits, Finset.mem_filter, Finset.mem_univ, true_and,
               List.mem_toFinset, List.mem_filter, List.mem_finRange, Bool.and_eq_true]
  rw [hset, List.toFinset_card_of_nodup hnodup]
  have hmap : weissEdges = (List.finRange 16).map edgeAt := by
    apply List.ext_getElem
    · simp [weissEdges_len]
    · intro i hi₁ hi₂
      simp [edgeAt]
  rw [hmap, List.filter_map, List.length_map]
  rfl

private def dpSumAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => cVal (acc / 2) * pow2Fast (eVal (m - acc))
  | k + 1, bit, rem, acc =>
    if rem % 2 == 1 then
      dpSumAux m k (2 * bit) (rem / 2) acc +
      dpSumAux m k (2 * bit) (rem / 2) (acc + bit)
    else
      dpSumAux m k (2 * bit) (rem / 2) acc

private lemma dpSumAux_eq (m : ℕ) : ∀ k bit rem acc : ℕ,
    dpSumAux m k bit rem acc =
      ((subMasksAux k rem).map fun x =>
        cVal ((acc + bit * x) / 2) * 2 ^ eVal (m - (acc + bit * x))).sum
  | 0, bit, rem, acc => by
    simp [dpSumAux, subMasksAux, pow2Fast_eq]
  | k + 1, bit, rem, acc => by
    simp only [dpSumAux, subMasksAux]
    by_cases h : rem % 2 = 1
    · simp only [h, beq_self_eq_true, ↓reduceIte, List.map_append, List.sum_append,
          dpSumAux_eq m k (2 * bit) (rem / 2) acc,
          dpSumAux_eq m k (2 * bit) (rem / 2) (acc + bit),
          List.map_map]
      congr 1
      · congr 1
        refine List.map_congr_left fun x _ => ?_
        have hx : acc + 2 * bit * x = acc + bit * (2 * x) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm bit 2 x]
        simp only [Function.comp_apply, hx]
      · congr 1
        refine List.map_congr_left fun x _ => ?_
        have hx : acc + bit + 2 * bit * x = acc + bit * (2 * x + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm bit 2 x]
          omega
        simp only [Function.comp_apply, hx]
    · have hb : (rem % 2 == 1) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, h,
          dpSumAux_eq m k (2 * bit) (rem / 2) acc, List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      have hx : acc + 2 * bit * x = acc + bit * (2 * x) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm bit 2 x]
      simp only [Function.comp_apply, hx]

private def dpCheckFn (k : ℕ) : Bool :=
  dpSumAux (2 * k + 1) 7 2 k 1 == pow2Fast (eVal (2 * k + 1))

private lemma dp_check_all : allRange 7 0 dpCheckFn = true := rfl

private lemma dp_table_check (k : ℕ) (hk : k < 128) :
    ((oddSubMasks k).map fun s => cVal (s / 2) * 2 ^ eVal (2 * k + 1 - s)).sum =
      2 ^ eVal (2 * k + 1) := by
  have htrue : dpCheckFn k = true :=
    allRange_true 7 0 dpCheckFn dp_check_all k (Nat.zero_le k) hk
  have heq := beq_iff_eq.mp htrue
  rw [dpSumAux_eq, pow2Fast_eq] at heq
  rw [oddSubMasks, List.map_map]
  rw [← heq]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  have hx : 1 + 2 * x = 2 * x + 1 := by omega
  simp only [Function.comp_apply, hx]

private lemma connSet_card_eq : ∀ k : ℕ, k < 128 →
    (connSet (maskBits (2 * k + 1))).card = cVal k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    let m := 2 * k + 1
    have hm : m < 256 := by omega
    have h0m : (0 : Fin 8) ∈ maskBits m := by
      simp [maskBits, m, Nat.testBit_zero]
    have hdp := dp_identity (maskBits m) h0m
    rw [edgesIn_card_eq m hm] at hdp
    have hbi : ((oddSubMasks k).toFinset).image maskBits =
        (maskBits m).powerset.filter (fun T => (0 : Fin 8) ∈ T) := by
      ext T
      simp only [Finset.mem_image, List.mem_toFinset, mem_oddSubMasks, Finset.mem_filter,
                 Finset.mem_powerset]
      constructor
      · rintro ⟨s, ⟨hslt, hs1, hsb⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [maskBits, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hsb v.val v.isLt hv
        · simp [maskBits, Nat.testBit_zero, hs1]
      · rintro ⟨hTsub, h0T⟩
        classical
        let f : ℕ → Bool := fun i => if h : i < 8 then decide (⟨i, h⟩ ∈ T) else false
        obtain ⟨s, hsdef⟩ : ∃ s, s = toMaskAux 8 f := ⟨_, rfl⟩
        have hslt : s < 256 := hsdef ▸ toMaskAux_lt 8 f
        have hsbit : ∀ v : Fin 8, s.testBit v.val = decide (v ∈ T) := by
          intro v
          rw [hsdef, toMaskAux_testBit 8 f v.val v.isLt]
          simp [f, v.isLt]
        have hs1 : s % 2 = 1 := by
          have := hsbit 0
          simp only [Fin.val_zero, Nat.testBit_zero, h0T, decide_true] at this
          exact beq_iff_eq.mp this
        refine ⟨s, ⟨hslt, hs1, fun i hi hbit => ?_⟩, ?_⟩
        · have hvT : (⟨i, hi⟩ : Fin 8) ∈ T := by
            have := hsbit ⟨i, hi⟩
            rw [hbit] at this
            exact of_decide_eq_true this.symm
          have hvM := hTsub hvT
          simp only [maskBits, Finset.mem_filter, Finset.mem_univ, true_and] at hvM
          exact hvM
        · ext v
          simp only [maskBits, Finset.mem_filter, Finset.mem_univ, true_and, hsbit, decide_eq_true_eq]
    have hinj : Set.InjOn maskBits (((oddSubMasks k).toFinset) : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, List.mem_toFinset, mem_oddSubMasks] at ha hb
      exact (maskBits_eq_iff ha.1 hb.1).mp hab
    rw [← hbi, Finset.sum_image hinj] at hdp
    have hsum_list : ∑ s ∈ (oddSubMasks k).toFinset,
        (connSet (maskBits s)).card * 2 ^ (edgesIn (maskBits m \ maskBits s)).card =
      ((oddSubMasks k).map fun s =>
        (connSet (maskBits s)).card * 2 ^ eVal (m - s)).sum := by
      rw [← List.sum_toFinset _ (oddSubMasks_nodup k)]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [List.mem_toFinset, mem_oddSubMasks] at hs
      rw [maskBits_sdiff hm hs.1 hs.2.2, edgesIn_card_eq (m - s) (by omega)]
    rw [hsum_list] at hdp
    have hmem_m : m ∈ oddSubMasks k := (mem_oddSubMasks k m).mpr ⟨hm, by omega, fun _ _ h => h⟩
    have hsplit : ∀ f : ℕ → ℕ, ((oddSubMasks k).map f).sum =
        f m + (((oddSubMasks k).erase m).map f).sum := by
      intro f
      have hperm : (oddSubMasks k).Perm (m :: (oddSubMasks k).erase m) :=
        List.perm_cons_erase hmem_m
      rw [(hperm.map f).sum_eq, List.map_cons, List.sum_cons]
    have h1 := hsplit (fun s => (connSet (maskBits s)).card * 2 ^ eVal (m - s))
    have h2 := hsplit (fun s => cVal (s / 2) * 2 ^ eVal (m - s))
    have hrest : (((oddSubMasks k).erase m).map fun s =>
        (connSet (maskBits s)).card * 2 ^ eVal (m - s)).sum =
      (((oddSubMasks k).erase m).map fun s =>
        cVal (s / 2) * 2 ^ eVal (m - s)).sum := by
      congr 1
      refine List.map_congr_left fun s hs => ?_
      have hsne : s ≠ m := by
        intro hEq
        subst hEq
        exact ((oddSubMasks_nodup k).not_mem_erase) hs
      have hsmem : s ∈ oddSubMasks k := List.mem_of_mem_erase hs
      obtain ⟨hslt, hs1, hsb⟩ := (mem_oddSubMasks k s).mp hsmem
      have hsle : s ≤ m := by
        have hAux : ∀ n a b : ℕ, a < 2 ^ n → b < 2 ^ n →
            (∀ i < n, a.testBit i = true → b.testBit i = true) → a ≤ b := by
          intro n
          induction n with
          | zero => intro a b ha hb _; omega
          | succ n ihn =>
            intro a b ha hb hle
            have hdiv := ihn (a / 2) (b / 2) (by rw [pow_succ'] at ha; omega)
              (by rw [pow_succ'] at hb; omega) (fun j hj hbit => by
                have := hle (j + 1) (by omega) (by rw [Nat.testBit_succ]; exact hbit)
                rwa [Nat.testBit_succ] at this)
            have hmod : a % 2 ≤ b % 2 := by
              rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
              · omega
              · have := hle 0 (by omega) (by simp [Nat.testBit_zero, ha1])
                simp [Nat.testBit_zero] at this; omega
            omega
        exact hAux 8 s m hslt hm hsb
      have hdiv_lt : s / 2 < k := by omega
      have hs_eq : 2 * (s / 2) + 1 = s := by omega
      rw [← hs_eq, ih (s / 2) hdiv_lt (by omega), hs_eq]
    have htbl : ((oddSubMasks k).map fun s => cVal (s / 2) * 2 ^ eVal (m - s)).sum = 2 ^ eVal m :=
      dp_table_check k hk
    rw [h1] at hdp
    rw [h2, ← hrest] at htbl
    have he0 : eVal (m - m) = 0 := by rw [Nat.sub_self]; rfl
    have hmd : m / 2 = k := by omega
    rw [he0, pow_zero, mul_one] at hdp htbl
    rw [hmd] at htbl
    change (connSet (maskBits m)).card = cVal k
    omega

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, weissSpanning_ncard⟩
  rw [weissConnectedSpanning_ncard]
  have h255 : maskBits 255 = Finset.univ := by decide
  rw [← h255]
  exact connSet_card_eq 127 (by omega)
