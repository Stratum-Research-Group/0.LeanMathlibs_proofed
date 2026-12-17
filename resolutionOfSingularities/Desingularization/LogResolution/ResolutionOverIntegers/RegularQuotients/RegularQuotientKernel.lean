import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.MinimalGeneratorsOfMaximalIdeal
open IsLocalRing
universe u

theorem ne_top_of_isLocalRing_quotient {R : Type*} [CommRing R] (J : Ideal R) [IsLocalRing (R ⧸ J)] : J ≠ ⊤ := by
  intro h
  have : (1 : R ⧸ J) = 0 := by
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem, h]; trivial
  exact one_ne_zero this

theorem mk_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] (J : Ideal R) [IsLocalRing (R ⧸ J)]
    {z : R} (hz : z ∈ maximalIdeal R) : Ideal.Quotient.mk J z ∈ maximalIdeal (R ⧸ J) := by
  by_contra hn
  have hu : IsUnit (Ideal.Quotient.mk J z) := not_not.mp ((IsLocalRing.mem_maximalIdeal _).not.mp hn)
  obtain ⟨w', hw'⟩ := hu.exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w'
  have h1 : z * w - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw', map_one, sub_self]
  have hJ : J ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal (ne_top_of_isLocalRing_quotient J)
  have h2 : (1 : R) ∈ maximalIdeal R := by
    have := (maximalIdeal R).sub_mem ((maximalIdeal R).mul_mem_right w hz) (hJ h1)
    simp at this
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h2)

theorem exists_lift_minimal_generators_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (J : Ideal R)
    [IsLocalRing (R ⧸ J)] :
    ∃ (k : ℕ) (y : Fin k → R), k = (maximalIdeal (R ⧸ J)).spanFinrank ∧ (∀ j, y j ∈ maximalIdeal R) ∧
      maximalIdeal R ≤ Ideal.span (Set.range y) ⊔ J := by
  classical
  have hfg : (maximalIdeal (R ⧸ J)).FG := IsNoetherian.noetherian _
  obtain ⟨T, hTc, hTs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  let e := T.equivFin
  let σ : R ⧸ J → R := Function.surjInv Ideal.Quotient.mk_surjective
  have hσ : ∀ a, Ideal.Quotient.mk J (σ a) = a := Function.surjInv_eq Ideal.Quotient.mk_surjective
  have hsub : (T : Set (R ⧸ J)) ⊆ maximalIdeal (R ⧸ J) := hTs ▸ Submodule.subset_span
  refine ⟨T.card, fun j => σ (e.symm j), hTc, fun j => ?_, ?_⟩
  · by_contra hn
    have hu : IsUnit (σ (e.symm j)) := not_not.mp ((IsLocalRing.mem_maximalIdeal _).not.mp hn)
    have := hu.map (Ideal.Quotient.mk J)
    rw [hσ] at this
    exact (IsLocalRing.mem_maximalIdeal _).mp (hsub (e.symm j).2) this
  · intro z hz
    have hz' := mk_mem_maximalIdeal J hz
    have hmap : (Ideal.span (Set.range fun j => σ (e.symm j))).map (Ideal.Quotient.mk J) =
        Ideal.span (T : Set (R ⧸ J)) := by
      rw [Ideal.map_span]
      congr 1
      ext a
      simp only [Set.mem_image, Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; rw [hσ]; exact (e.symm j).2
      · intro ha; exact ⟨σ a, ⟨e ⟨a, ha⟩, by simp⟩, hσ a⟩
    have : z ∈ Ideal.comap (Ideal.Quotient.mk J)
        (Ideal.map (Ideal.Quotient.mk J) (Ideal.span (Set.range fun j => σ (e.symm j)))) := by
      have hTs' : Ideal.span (T : Set (R ⧸ J)) = maximalIdeal (R ⧸ J) := hTs
      rw [Ideal.mem_comap, hmap, hTs']; exact hz'
    rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at this

theorem linearIndependent_toCotangent_of_finrank_eq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {s k : ℕ}
    (x : Fin s → R) (y : Fin k → R) (hx : ∀ l, x l ∈ maximalIdeal R) (hy : ∀ j, y j ∈ maximalIdeal R)
    (hspan : maximalIdeal R ≤ Ideal.span (Set.range x) ⊔ Ideal.span (Set.range y))
    (hrank : Module.finrank (ResidueField R) (CotangentSpace R) = s + k) :
    LinearIndependent (ResidueField R) (fun l => (maximalIdeal R).toCotangent ⟨x l, hx l⟩) := by
  let f : Fin s ⊕ Fin k → maximalIdeal R := Sum.elim (fun l => ⟨x l, hx l⟩) (fun j => ⟨y j, hy j⟩)
  have hf : Submodule.span R (Set.range f) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (f i).2
    · refine hspan.trans (sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_))
      · rintro _ ⟨l, rfl⟩; exact ⟨Sum.inl l, rfl⟩
      · rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩
  have htop := (CotangentSpace.span_image_eq_top_iff (R := R)).mpr hf
  let b : Fin s ⊕ Fin k → CotangentSpace R := fun i => (maximalIdeal R).toCotangent (f i)
  have hrb : Set.range b = (maximalIdeal R).toCotangent '' Set.range f := Set.range_comp _ _
  have hb : LinearIndependent (ResidueField R) b := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · rw [hrb, htop]
    · simp [hrank]
  exact hb.comp Sum.inl Sum.inl_injective

theorem ncard_range_le {R : Type*} {k : ℕ} (y : Fin k → R) : (Set.range y).ncard ≤ k := by
  classical
  have : Set.range y = ((Finset.univ.image y : Finset R) : Set R) := by simp
  rw [this, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

theorem eq_bot_of_le_maximalIdeal_sq {R : Type*} [CommRing R] [IsRegularLocalRing R] (I : Ideal R)
    [IsRegularLocalRing (R ⧸ I)] (hI : I ≤ maximalIdeal R ^ 2) : I = ⊥ := by
  obtain ⟨k, y, hk, hy, hle⟩ := exists_lift_minimal_generators_maximalIdeal I
  have hm : maximalIdeal R ≤ Ideal.span (Set.range y) := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge
    refine hle.trans (sup_le_sup_left (hI.trans (le_of_eq ?_)) _)
    rw [pow_two, smul_eq_mul]
  have hmeq : maximalIdeal R = Ideal.span (Set.range y) :=
    le_antisymm hm (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hy j))
  have hle2 : (maximalIdeal R).spanFinrank ≤ k := by
    rw [hmeq]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range y)).trans (ncard_range_le y)
  have hdimR : ringKrullDim R = ((maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  have hdimQ : ringKrullDim (R ⧸ I) = (k : WithBot ℕ∞) := by
    rw [hk]; exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)).symm
  by_contra hne
  obtain ⟨r, hrI, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnzd : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hr0
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
  have hrle : Ideal.span {r} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hrI
  have h2 : ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ Ideal.span {r}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hrle) (Ideal.Quotient.factor_surjective hrle)
  have h3 : ringKrullDim (R ⧸ I) + 1 ≤ ringKrullDim R := (by gcongr : ringKrullDim (R ⧸ I) + 1 ≤ ringKrullDim (R ⧸ Ideal.span {r}) + 1).trans h1
  rw [hdimQ, hdimR] at h3
  have h4 : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by
    exact_mod_cast h3
  have h5 : k + 1 ≤ (maximalIdeal R).spanFinrank := by exact_mod_cast h4
  omega

theorem exists_span_eq_of_spanFinrank_eq (n : ℕ) : ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (I : Ideal R)
    [IsRegularLocalRing (R ⧸ I)], (maximalIdeal R).spanFinrank = n →
    ∃ (s : ℕ) (x : Fin s → R), (∀ l, x l ∈ maximalIdeal R) ∧ I = Ideal.span (Set.range x) ∧
      ringKrullDim R = (s : WithBot ℕ∞) + ringKrullDim (R ⧸ I) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R _ _ I _ hn
  by_cases hI : I = ⊥
  · subst hI
    refine ⟨0, Fin.elim0, fun l => l.elim0, by simp, ?_⟩
    rw [Nat.cast_zero, zero_add, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)]
  have hnot : ¬ I ≤ maximalIdeal R ^ 2 := fun h => hI (eq_bot_of_le_maximalIdeal_sq I h)
  obtain ⟨x0, hx0I, hx0⟩ := Set.not_subset.mp hnot
  have hIm : I ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal (ne_top_of_isLocalRing_quotient I)
  have hx0m := hIm hx0I
  have : IsRegularLocalRing (R ⧸ Ideal.span {x0}) := IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hx0m hx0
  have hdim' := IsRegularLocalRing.ringKrullDim_quotient_span_singleton_add_one hx0m hx0
  have hle : Ideal.span {x0} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hx0I
  let e : (R ⧸ Ideal.span {x0}) ⧸ I.map (Ideal.Quotient.mk (Ideal.span {x0})) ≃+* R ⧸ I :=
    DoubleQuot.quotQuotEquivQuotOfLE hle
  have : IsRegularLocalRing ((R ⧸ Ideal.span {x0}) ⧸ I.map (Ideal.Quotient.mk (Ideal.span {x0}))) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  have hn' : (maximalIdeal (R ⧸ Ideal.span {x0})).spanFinrank < n := by
    have a1 := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ Ideal.span {x0}))
    have a2 := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R))
    rw [hn] at a2
    rw [← a1, ← a2] at hdim'
    have : (maximalIdeal (R ⧸ Ideal.span {x0})).spanFinrank + 1 = n := by exact_mod_cast hdim'
    omega
  obtain ⟨t, x', hx'm, hI', hdimI'⟩ := ih _ hn' (R ⧸ Ideal.span {x0})
    (I.map (Ideal.Quotient.mk (Ideal.span {x0}))) rfl
  have hlift : ∀ l, ∃ z, z ∈ I ∧ Ideal.Quotient.mk (Ideal.span {x0}) z = x' l := by
    intro l
    have : x' l ∈ I.map (Ideal.Quotient.mk (Ideal.span {x0})) := by
      rw [hI']; exact Ideal.subset_span ⟨l, rfl⟩
    exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp this
  choose z hzI hz using hlift
  refine ⟨t + 1, Fin.cons x0 z, ?_, ?_, ?_⟩
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa using hx0m
    · simpa using hIm (hzI i)
  · apply le_antisymm
    · intro a ha
      have h1 : Ideal.Quotient.mk (Ideal.span {x0}) a ∈ I.map (Ideal.Quotient.mk (Ideal.span {x0})) :=
        Ideal.mem_map_of_mem _ ha
      have hspan : Ideal.span (Set.range x') =
          Ideal.map (Ideal.Quotient.mk (Ideal.span {x0})) (Ideal.span (Set.range z)) := by
        rw [Ideal.map_span, ← Set.range_comp]
        congr 1
        ext b
        simp [hz]
      rw [hI', hspan] at h1
      have h2 : a ∈ Ideal.comap (Ideal.Quotient.mk (Ideal.span {x0}))
          (Ideal.map (Ideal.Quotient.mk (Ideal.span {x0})) (Ideal.span (Set.range z))) := h1
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h2
      refine (show Ideal.span (Set.range z) ⊔ Ideal.span {x0} ≤
          Ideal.span (Set.range (Fin.cons x0 z : Fin (t + 1) → R)) from
        sup_le (Ideal.span_mono ?_) (Ideal.span_mono ?_)) h2
      · rintro _ ⟨l, rfl⟩; exact ⟨l.succ, by simp⟩
      · rintro _ hb; rw [Set.mem_singleton_iff] at hb; subst hb; exact ⟨0, by simp⟩
    · rw [Ideal.span_le]
      rintro _ ⟨l, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) l
      · simpa using hx0I
      · simpa using hzI i
  · rw [← hdim', hdimI', ringKrullDim_eq_of_ringEquiv e]
    push_cast
    exact add_right_comm _ _ _

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.MinimalGeneratorsOfMaximalIdeal

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
open IsLocalRing
universe u

theorem kerOfRegularQuotientGeneratedByParameters : KerOfRegularQuotientGeneratedByParameters.{u} := by
  intro R _ _ _ I _ _
  obtain ⟨s, x, hx, hI, hdim⟩ := MinimalGeneratorsOfMaximalIdeal.exists_span_eq_of_spanFinrank_eq _ R I rfl
  obtain ⟨k, y, hk, hy, hle⟩ := MinimalGeneratorsOfMaximalIdeal.exists_lift_minimal_generators_maximalIdeal I
  refine ⟨s, x, ⟨hx, ?_⟩, hI, hdim⟩
  apply MinimalGeneratorsOfMaximalIdeal.linearIndependent_toCotangent_of_finrank_eq x y hx hy
  · rw [← hI, sup_comm]; exact hle
  · rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    have a1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    have a2 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)
    rw [← a1, ← a2, ← hk] at hdim
    exact_mod_cast hdim

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
