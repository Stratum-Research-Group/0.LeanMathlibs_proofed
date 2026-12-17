import Mathlib
import Desingularization.FunctorialResolution.Ingredients.FlatDescentAndRegularity
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
import Desingularization.StatementDefinitionsSupplement
open IsLocalRing

universe u

namespace Desingularization.FunctorialResolution.RegularityUnderFlatMaps

theorem span_eq_maximalIdeal_iff_cotangent_span {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (W : Finset B)
    (hW : ∀ x ∈ W, x ∈ maximalIdeal B) :
    Ideal.span (W : Set B) = maximalIdeal B ↔
      Submodule.span (ResidueField B)
        ((maximalIdeal B).toCotangent '' {x : maximalIdeal B | x.1 ∈ W}) = ⊤ := by
  rw [IsLocalRing.CotangentSpace.span_image_eq_top_iff]
  have himg : ((maximalIdeal B).subtype '' {x : maximalIdeal B | x.1 ∈ W}) = (W : Set B) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, hW y hy⟩, hy, rfl⟩
  constructor
  · intro h
    apply Submodule.map_injective_of_injective (maximalIdeal B).injective_subtype
    rw [Submodule.map_span, himg, Submodule.map_subtype_top]
    exact h
  · intro h
    have h' := congrArg (Submodule.map (maximalIdeal B).subtype) h
    rwa [Submodule.map_span, himg, Submodule.map_subtype_top] at h'

theorem exists_subset_span_eq_maximalIdeal_card {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (U : Finset B) (hU : Ideal.span (U : Set B) = maximalIdeal B) :
    ∃ U' ⊆ U, Ideal.span (U' : Set B) = maximalIdeal B ∧
      U'.card = (maximalIdeal B).spanFinrank := by
  classical
  have hUm : ∀ x ∈ U, x ∈ maximalIdeal B := fun x hx => hU ▸ Ideal.subset_span hx
  have hs : Submodule.span (ResidueField B)
      ((maximalIdeal B).toCotangent '' {x : maximalIdeal B | x.1 ∈ U}) = ⊤ :=
    (span_eq_maximalIdeal_iff_cotangent_span U hUm).1 hU
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent (ResidueField B)
    ((maximalIdeal B).toCotangent '' {x : maximalIdeal B | x.1 ∈ U})
  have hsfin : {x : maximalIdeal B | x.1 ∈ U}.Finite :=
    U.finite_toSet.preimage Subtype.val_injective.injOn
  have hbfin : b.Finite := (hsfin.image _).subset hbs
  have hpre : ∀ v ∈ b, ∃ x : maximalIdeal B, x.1 ∈ U ∧ (maximalIdeal B).toCotangent x = v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := hbs hv
    exact ⟨x, hx, rfl⟩
  choose! g hgU hgf using hpre
  have hinj : Set.InjOn (fun v => (g v).1) (hbfin.toFinset : Set _) := by
    intro v hv w hw hvw
    rw [Set.Finite.coe_toFinset] at hv hw
    rw [← hgf v hv, ← hgf w hw, Subtype.ext hvw]
  refine ⟨hbfin.toFinset.image (fun v => (g v).1), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact hgU v (hbfin.mem_toFinset.1 hv)
  · rw [span_eq_maximalIdeal_iff_cotangent_span]
    · rw [eq_top_iff, ← hs, ← hbspan]
      apply Submodule.span_mono
      intro v hv
      exact ⟨g v, Finset.mem_image.2 ⟨v, hbfin.mem_toFinset.2 hv, rfl⟩, hgf v hv⟩
    · intro x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      exact (g v).2
  · rw [Finset.card_image_of_injOn hinj, IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    have := hbfin.fintype
    rw [Set.Finite.card_toFinset]
    have hfr := finrank_span_eq_card hbli
    rw [Subtype.range_coe, hbspan, hs, finrank_top] at hfr
    exact hfr.symm

theorem exists_subset_span_eq_card_le_height {B : Type u} [CommRing B] [IsRegularLocalRing B] (I : Ideal B) 
    (G T : Finset B) (hGI : Ideal.span (G : Set B) = I)
    (hspan : Ideal.span ((G : Set B) ∪ (T : Set B)) = maximalIdeal B)
    (hht : I.height + T.card ≤ (maximalIdeal B).spanFinrank) :
    ∃ G' ⊆ G, Ideal.span (G' : Set B) = I ∧ (G'.card : ℕ∞) ≤ I.height := by
  classical
  have hGT : ∀ x ∈ G ∪ T, x ∈ maximalIdeal B := by
    intro x hx
    rw [← hspan]
    apply Ideal.subset_span
    rw [Finset.mem_union] at hx
    exact hx
  have hspan' : Ideal.span ((G ∪ T : Finset B) : Set B) = maximalIdeal B := by
    rw [Finset.coe_union]
    exact hspan
  have htop := (span_eq_maximalIdeal_iff_cotangent_span (G ∪ T) hGT).1 hspan'
  have hsGfin : {x : maximalIdeal B | x.1 ∈ G}.Finite :=
    G.finite_toSet.preimage Subtype.val_injective.injOn
  have hsTfin : {x : maximalIdeal B | x.1 ∈ T}.Finite :=
    T.finite_toSet.preimage Subtype.val_injective.injOn
  obtain ⟨bT, hbTsub, -, hbTspan, hbTli⟩ := exists_linearIndepOn_id_extension
    (linearIndepOn_empty (ResidueField B) id)
    (Set.empty_subset ((maximalIdeal B).toCotangent '' {x : maximalIdeal B | x.1 ∈ T}))
  obtain ⟨b, hbsub, hbTb, hbspan, hbli⟩ := exists_linearIndepOn_id_extension hbTli
    (Set.subset_union_right :
      bT ⊆ (maximalIdeal B).toCotangent '' {x : maximalIdeal B | x.1 ∈ G} ∪ bT)
  have hbtop : Submodule.span (ResidueField B) b = ⊤ := by
    rw [eq_top_iff, ← htop, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hbspan (Or.inl ⟨x, hx, rfl⟩)
    · exact Submodule.span_mono hbTb (hbTspan ⟨x, hx, rfl⟩)
  have hbTfin : bT.Finite := (hsTfin.image _).subset hbTsub
  have hbfin : b.Finite := ((hsGfin.image _).union hbTfin).subset hbsub
  have hbGfin : (b \ bT).Finite := hbfin.sdiff
  have hpreG : ∀ v ∈ b \ bT, ∃ x : maximalIdeal B, x.1 ∈ G ∧ (maximalIdeal B).toCotangent x = v := by
    intro v hv
    rcases hbsub hv.1 with ⟨x, hx, rfl⟩ | h
    · exact ⟨x, hx, rfl⟩
    · exact absurd h hv.2
  have hpreT : ∀ v ∈ bT, ∃ x : maximalIdeal B, x.1 ∈ T ∧ (maximalIdeal B).toCotangent x = v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := hbTsub hv
    exact ⟨x, hx, rfl⟩
  choose! gG hgG hgGf using hpreG
  choose! gT hgT hgTf using hpreT
  have := hbGfin.to_subtype
  have := hbTfin.to_subtype
  obtain ⟨p, hp⟩ : ∃ p, Nat.card (b \ bT : Set _) = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Nat.card bT = q := ⟨_, rfl⟩
  let eG : (b \ bT : Set _) ≃ Fin p := (Finite.equivFin _).trans (finCongr hp)
  let eT : bT ≃ Fin q := (Finite.equivFin _).trans (finCongr hq)
  let zG : Fin p → B := fun i => (gG (eG.symm i).1).1
  let zT : Fin q → B := fun i => (gT (eT.symm i).1).1
  let z : Fin (p + q) → B := Fin.append zG zT
  have hcard : p + q = (maximalIdeal B).spanFinrank := by
    have : Fintype b := hbfin.fintype
    rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    have hfr := finrank_span_set_eq_card hbli
    rw [hbtop, finrank_top] at hfr
    rw [hfr, ← Set.ncard_eq_toFinset_card', ← hp, ← hq, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, Set.ncard_sdiff_add_ncard_of_subset hbTb hbfin]
  have hdim : ringKrullDim B = ((p + q : ℕ) : WithBot ℕ∞) := by
    rw [hcard, IsRegularLocalRing.spanFinrank_maximalIdeal]
  have hzspan : Ideal.span (Set.range z) = maximalIdeal B := by
    have hW : ∀ x ∈ Finset.univ.image z, x ∈ maximalIdeal B := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      induction i using Fin.addCases with
      | left j => simp only [z, Fin.append_left]; exact (gG _).2
      | right j => simp only [z, Fin.append_right]; exact (gT _).2
    have h := (span_eq_maximalIdeal_iff_cotangent_span _ hW).2 ?_
    · rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h
    · rw [eq_top_iff, ← hbtop, Submodule.span_le]
      intro v hv
      by_cases hvT : v ∈ bT
      · refine Submodule.subset_span ⟨gT v, Finset.mem_image.2
          ⟨Fin.natAdd p (eT ⟨v, hvT⟩), Finset.mem_univ _, ?_⟩, hgTf v hvT⟩
        simp [z, zT, Fin.append_right]
      · refine Submodule.subset_span ⟨gG v, Finset.mem_image.2
          ⟨Fin.castAdd q (eG ⟨v, hv, hvT⟩), Finset.mem_univ _, ?_⟩, hgGf v ⟨hv, hvT⟩⟩
        simp [z, zG, Fin.append_left]
  let S : Finset (Fin (p + q)) := Finset.univ.image (Fin.castAdd q)
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective p q), Finset.card_univ,
      Fintype.card_fin]
  have hzS : z '' (S : Set (Fin (p + q))) = Set.range zG := by
    ext y
    simp [S, z, Fin.append_left]
  have hzG : ∀ i, zG i ∈ G := fun i => hgG _ (eG.symm i).2
  set J := Ideal.span (Set.range zG) with hJdef
  have hJh : J.height = p := by
    have h := Desingularization.NormalCrossings.CoordinateIdeals.height_span_image_eq_card
      hzspan hdim S
    rw [hzS, hScard] at h
    exact h
  have hJprime : J.IsPrime := by
    have h := Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hzspan hdim S
    rw [hzS] at h
    exact h
  have hJI : J ≤ I := by
    rw [← hGI, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span (hzG i)
  have hpI : (p : ℕ∞) ≤ I.height := hJh ▸ Ideal.height_mono hJI
  have hqT : q ≤ T.card := by
    rw [← hq, Nat.card_coe_set_eq]
    calc bT.ncard ≤ ((maximalIdeal B).toCotangent '' {x : maximalIdeal B | x.1 ∈ T}).ncard :=
          Set.ncard_le_ncard hbTsub (hsTfin.image _)
      _ ≤ {x : maximalIdeal B | x.1 ∈ T}.ncard := Set.ncard_image_le hsTfin
      _ ≤ (T : Set B).ncard :=
          Set.ncard_le_ncard_of_injOn Subtype.val (fun x hx => hx)
            Subtype.val_injective.injOn T.finite_toSet
      _ = T.card := Set.ncard_coe_finset T
  have hIp : I.height ≤ p := by
    have h1 : I.height + T.card ≤ (p : ℕ∞) + T.card := by
      calc I.height + T.card ≤ (maximalIdeal B).spanFinrank := hht
        _ = ((p + q : ℕ) : ℕ∞) := by rw [hcard]
        _ ≤ (p : ℕ∞) + T.card := by exact_mod_cast Nat.add_le_add_left hqT p
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 h1
  have hIJ : I = J := by
    by_contra hne
    have hlt : J < I := lt_of_le_of_ne hJI (Ne.symm hne)
    have h1 : (p : ℕ∞) + 1 ≤ I.height := by
      rw [Ideal.height_eq_inf_minimalPrimes]
      refine le_iInf₂ fun P hP => ?_
      have hPp : P.IsPrime := hP.1.1
      rw [← hJh]
      exact Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_lt_of_le hlt hP.1.2)
    have h2 := h1.trans hIp
    exact absurd h2 (by exact_mod_cast Nat.not_succ_le_self p)
  refine ⟨S.image z, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    simp only [z, Fin.append_left]
    exact hzG j
  · rw [Finset.coe_image, hzS, hIJ]
  · calc (((S.image z).card : ℕ) : ℕ∞) ≤ (S.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
      _ = p := by rw [hScard]
      _ ≤ I.height := hpI

theorem isRegularLocalRing_iff_spanFinrank_le_height (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    IsRegularLocalRing R ↔ ((maximalIdeal R).spanFinrank : ℕ∞) ≤ (maximalIdeal R).height := by
  have h2 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
  constructor
  · intro h
    have h1 := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans h2.symm
    exact_mod_cast h1.le
  · intro h
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [← h2]
    exact_mod_cast h

theorem spanFinrank_span_le_card {R : Type u} [CommRing R] (s : Finset R) :
    (Ideal.span (s : Set R)).spanFinrank ≤ s.card := by
  exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le s

theorem regular_iff_of_flat_of_regular_closedFiber : Desingularization.FunctorialResolution.Ingredients.RegularIffOfFlatWithRegularClosedFiber.{u} := by
  intro A B _ _ _ _ _ _ _ _ _ hF
  classical
  have := Algebra.HasGoingDown.of_flat (R := A) (S := B)
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := A) (B := B)
  have hmAB : maximalIdeal A ≤ Ideal.comap (algebraMap A B) (maximalIdeal B) :=
    fun x hx => map_nonunit (algebraMap A B) x hx
  have hcomapB : Ideal.comap (algebraMap A B) (maximalIdeal B) = maximalIdeal A :=
    ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le
      (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal B).ne_top) hmAB).symm
  have hIB0 : Ideal.map (algebraMap A B) (maximalIdeal A) ≤ maximalIdeal B :=
    Ideal.map_le_iff_le_comap.2 hmAB
  generalize hIdef : Ideal.map (algebraMap A B) (maximalIdeal A) = I at hF hIB0
  have hmF : Ideal.map (Ideal.Quotient.mk I) (maximalIdeal B) = maximalIdeal (B ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hdimB : (maximalIdeal B).height =
      (maximalIdeal A).height + (maximalIdeal (B ⧸ I)).height := by
    have : (maximalIdeal B).LiesOver (maximalIdeal A) := ⟨hcomapB.symm⟩
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal B),
      hIdef, hmF]
  obtain ⟨UA, hUAcard, hUAspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal A)).exists_span_finset_card_eq_spanFinrank
  obtain ⟨UF, hUFcard, hUFspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal (B ⧸ I))).exists_span_finset_card_eq_spanFinrank
  have hUAspan' : Ideal.span (UA : Set A) = maximalIdeal A := hUAspan
  have hUFspan' : Ideal.span (UF : Set (B ⧸ I)) = maximalIdeal (B ⧸ I) := hUFspan
  let s := Function.surjInv (Ideal.Quotient.mk_surjective (I := I))
  have hs : ∀ y, Ideal.Quotient.mk I (s y) = y := Function.surjInv_eq _
  let G := UA.image (algebraMap A B)
  let T := UF.image s
  have hGI : Ideal.span (G : Set B) = I := by
    rw [← hIdef, ← hUAspan', Ideal.map_span, Finset.coe_image]
  have hπT : Ideal.Quotient.mk I '' (T : Set B) = UF := by
    rw [Finset.coe_image, Set.image_image]
    simp [hs]
  have hcomapF : Ideal.comap (Ideal.Quotient.mk I) (maximalIdeal (B ⧸ I)) ≤ maximalIdeal B :=
    IsLocalRing.le_maximalIdeal
      (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
  have hUFm : ∀ y ∈ UF, y ∈ maximalIdeal (B ⧸ I) :=
    fun y hy => hUFspan' ▸ Ideal.subset_span hy
  have hGTspan : Ideal.span ((G : Set B) ∪ (T : Set B)) = maximalIdeal B := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (hx | hx)
      · exact hIB0 (hGI ▸ Ideal.subset_span hx)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        apply hcomapF
        rw [Ideal.mem_comap, hs]
        exact hUFm y hy
    · intro x hx
      have h0 : Ideal.Quotient.mk I x ∈ maximalIdeal (B ⧸ I) :=
        hmF ▸ Ideal.mem_map_of_mem _ hx
      have h1 : Ideal.Quotient.mk I x ∈
          Ideal.map (Ideal.Quotient.mk I) (Ideal.span (T : Set B)) := by
        rw [Ideal.map_span, hπT, hUFspan']
        exact h0
      rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
        Ideal.mk_ker] at h1
      rw [Ideal.span_union, hGI, sup_comm]
      exact h1
  have hFle : (UF.card : ℕ∞) ≤ (maximalIdeal (B ⧸ I)).height := by
    have h := (isRegularLocalRing_iff_spanFinrank_le_height (B ⧸ I)).1 hF
    rw [← hUFcard] at h
    exact h
  have hTcard : T.card ≤ UF.card := Finset.card_image_le
  constructor
  · intro hA
    have hAle := (isRegularLocalRing_iff_spanFinrank_le_height A).1 hA
    rw [← hUAcard] at hAle
    apply (isRegularLocalRing_iff_spanFinrank_le_height B).2
    have hGT' : Ideal.span ((G ∪ T : Finset B) : Set B) = maximalIdeal B := by
      rw [Finset.coe_union]
      exact hGTspan
    calc (((maximalIdeal B).spanFinrank : ℕ) : ℕ∞)
        = ((Ideal.span ((G ∪ T : Finset B) : Set B)).spanFinrank : ℕ∞) := by rw [hGT']
      _ ≤ ((G ∪ T).card : ℕ∞) := by exact_mod_cast spanFinrank_span_le_card _
      _ ≤ ((G.card + T.card : ℕ) : ℕ∞) := by exact_mod_cast Finset.card_union_le G T
      _ ≤ ((UA.card + UF.card : ℕ) : ℕ∞) := by
          exact_mod_cast Nat.add_le_add Finset.card_image_le hTcard
      _ ≤ (maximalIdeal A).height + (maximalIdeal (B ⧸ I)).height := by
          push_cast
          exact add_le_add hAle hFle
      _ = (maximalIdeal B).height := hdimB.symm
  · intro hB
    have hBle : (maximalIdeal B).height ≤ (maximalIdeal B).spanFinrank := by
      have h := ringKrullDim_le_spanFinrank_maximalIdeal B
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at h
      exact_mod_cast h
    have hIh : I.height ≤ (maximalIdeal A).height := by
      have hItop : I ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top hIB0
      obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hItop
      have hPp : P.IsPrime := hP.1.1
      have hIP : I ≤ P := hP.1.2
      have hcomapP : Ideal.comap (algebraMap A B) P = maximalIdeal A := by
        refine ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le
          (Ideal.comap_ne_top _ hPp.ne_top) ?_).symm
        rw [← Ideal.map_le_iff_le_comap, hIdef]
        exact hIP
      have : P.LiesOver (maximalIdeal A) := ⟨hcomapP.symm⟩
      have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by
        rw [Ideal.mk_ker]
        exact hIP
      have hmp : (Ideal.map (Ideal.Quotient.mk I) P).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
      have hPmin : Ideal.map (Ideal.Quotient.mk I) P ∈ minimalPrimes (B ⧸ I) := by
        refine ⟨⟨hmp, bot_le⟩, fun ⦃Q⦄ hQ hQle => ?_⟩
        have hQp : Q.IsPrime := hQ.1
        have h1 : P ≤ Ideal.comap (Ideal.Quotient.mk I) Q := by
          refine hP.2 ⟨Ideal.comap_isPrime _ Q, ?_⟩ ?_
          · intro x hx
            rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
            exact Q.zero_mem
          · intro x hx
            have h2 := hQle (Ideal.mem_comap.1 hx)
            rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
              sup_eq_left.2 hker] at h2
            exact h2
        calc Ideal.map (Ideal.Quotient.mk I) P
            ≤ Ideal.map (Ideal.Quotient.mk I) (Ideal.comap (Ideal.Quotient.mk I) Q) :=
              Ideal.map_mono h1
          _ = Q := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q
      have h0 : (Ideal.map (Ideal.Quotient.mk I) P).height = 0 :=
        Ideal.height_eq_zero_iff.2 hPmin
      calc I.height ≤ P.height := by
            rw [Ideal.height_eq_inf_minimalPrimes]
            exact iInf₂_le P hP
        _ = (maximalIdeal A).height := by
          rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) P, hIdef,
            h0, add_zero]
    have hht : I.height + T.card ≤ (maximalIdeal B).spanFinrank := by
      calc I.height + T.card ≤ (maximalIdeal A).height + (maximalIdeal (B ⧸ I)).height :=
            add_le_add hIh (le_trans (by exact_mod_cast hTcard) hFle)
        _ = (maximalIdeal B).height := hdimB.symm
        _ ≤ _ := hBle
    obtain ⟨G', hG'G, hG'span, hG'card⟩ :=
      exists_subset_span_eq_card_le_height I G T hGI hGTspan hht
    have hpre : ∀ y ∈ G', ∃ x ∈ UA, algebraMap A B x = y :=
      fun y hy => Finset.mem_image.1 (hG'G hy)
    choose! r hrU hrf using hpre
    let S' := G'.image r
    have hS'img : algebraMap A B '' (S' : Set A) = G' := by
      ext y
      simp only [S', Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
        rw [hrf y' hy']
        exact hy'
      · intro hy
        exact ⟨r y, ⟨y, hy, rfl⟩, hrf y hy⟩
    have hS'span : Ideal.span (S' : Set A) = maximalIdeal A := by
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span (S' : Set A)),
        Ideal.map_span, hS'img, hG'span, ← hIdef, Ideal.comap_map_eq_self_of_faithfullyFlat]
    apply (isRegularLocalRing_iff_spanFinrank_le_height A).2
    calc (((maximalIdeal A).spanFinrank : ℕ) : ℕ∞)
        = ((Ideal.span (S' : Set A)).spanFinrank : ℕ∞) := by rw [hS'span]
      _ ≤ S'.card := by exact_mod_cast spanFinrank_span_le_card S'
      _ ≤ G'.card := by exact_mod_cast Finset.card_image_le
      _ ≤ I.height := hG'card
      _ ≤ _ := hIh

end Desingularization.FunctorialResolution.RegularityUnderFlatMaps
