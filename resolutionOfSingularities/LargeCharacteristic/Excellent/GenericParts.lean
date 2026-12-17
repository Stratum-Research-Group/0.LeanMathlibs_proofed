import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.MonicSystem
import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Foundations.Ultraproduct
import LargeCharacteristic.Descent.LiftProjection
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.LocalInvariant.BaseChangeCore
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.Cohen

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic

open IsLocalRing

namespace Excellent

theorem excGeneric_isLocalCompletion_ringEquiv {A B B' : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [CommRing B'] [IsLocalRing B'] {ψ : A →+* B}
    (hψ : LocalInvariant.IsLocalCompletion ψ) (α : B ≃+* B') :
    LocalInvariant.IsLocalCompletion (α.toRingHom.comp ψ) := by
  have hm : (maximalIdeal B).map α = maximalIdeal B' := by
    ext y
    rw [Ideal.mem_map_of_equiv, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ hu
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
      exact hx (by simpa using hu.map (α.symm : B' →+* B))
    · intro hy
      refine ⟨α.symm y, ?_, by simp⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu => hy (by simpa using hu.map (α : B →+* B'))
  have hpow : ∀ k : ℕ, (maximalIdeal B' ^ k).comap α = maximalIdeal B ^ k := by
    intro k
    rw [← hm, ← Ideal.map_pow, Ideal.comap_map_of_bijective _ α.bijective]
  refine ⟨?_, fun k => ?_, fun k y' => ?_⟩
  · rw [← hm]
    exact (IsAdicComplete.congr_ringEquiv (maximalIdeal B) α).mpr hψ.isAdicComplete
  · rw [← Ideal.comap_comap]
    erw [hpow k]
    exact hψ.comap_pow k
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
    obtain ⟨a, ha⟩ := hψ.surjective_mod_pow k (Ideal.Quotient.mk _ (α.symm y))
    refine ⟨a, ?_⟩
    simp only [RingHom.comp_apply] at ha ⊢
    rw [Ideal.Quotient.eq] at ha ⊢
    have h1 : α (ψ a - α.symm y) ∈ maximalIdeal B' ^ k := by
      rw [← Ideal.mem_comap]
      erw [hpow k]
      exact ha
    simpa using h1

theorem excGeneric_completion_ident {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [CharP O p] {n : ℕ} (t : Fin n → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (hn : ringKrullDim O = n) :
    ∃ ψ : O →+* MvPowerSeries (Fin n) (ResidueField O), LocalInvariant.IsLocalCompletion ψ ∧
      ∀ i, ψ (t i) = MvPowerSeries.X i := by
  classical
  have hp : p.Prime := Fact.out
  haveI := completion_isNoetherianRing O p
  have hL := LocalInvariant.isLocalCompletion_adicCompletion O
  haveI : CharP (AdicCompletion (maximalIdeal O) O) p := by
    have h0 := congrArg (algebraMap O (AdicCompletion (maximalIdeal O) O)) (CharP.cast_eq_zero O p)
    rw [map_natCast, map_zero] at h0
    exact (CharP.charP_iff_prime_eq_zero hp).mpr h0
  haveI : CharP (ResidueField (AdicCompletion (maximalIdeal O) O)) p := by
    have h0 := congrArg (residue (AdicCompletion (maximalIdeal O) O))
      (CharP.cast_eq_zero (AdicCompletion (maximalIdeal O) O) p)
    rw [map_natCast, map_zero] at h0
    exact (CharP.charP_iff_prime_eq_zero hp).mpr h0
  obtain ⟨ι, hι⟩ := exists_coefficientField (D := AdicCompletion (maximalIdeal O) O) (p := p)
  have hmD := LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hL
  let t' : Fin n → AdicCompletion (maximalIdeal O) O :=
    fun i => algebraMap O (AdicCompletion (maximalIdeal O) O) (t i)
  have hspan' : Ideal.span (Set.range t') = maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
    rw [← hmD]
    have h3 := congrArg (Ideal.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) ht
    rw [Ideal.map_span] at h3
    rw [← h3, ← Set.range_comp]
    rfl
  have hnD : ringKrullDim (AdicCompletion (maximalIdeal O) O) = n :=
    (completion_ringKrullDim O p).trans hn
  obtain ⟨Φ, hΦC, hΦX, -, -⟩ := Descent.liftProjection_exists_projection ι hι hnD t' Fin.elim0
    (by simpa using hspan') (fun i => i.elim0)
  have hbij := cohen_bijective ι hι hnD t' hspan' Φ hΦC hΦX
  let eΦ := RingEquiv.ofBijective Φ hbij
  have hres : Function.Surjective (ResidueField.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) := by
    intro c
    obtain ⟨d, rfl⟩ := residue_surjective c
    obtain ⟨a, ha⟩ := hL.surjective_mod_pow 1 (Ideal.Quotient.mk _ d)
    refine ⟨residue O a, ?_⟩
    rw [ResidueField.map_residue]
    have h1 : algebraMap O (AdicCompletion (maximalIdeal O) O) a - d ∈
        maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
      have := Ideal.Quotient.eq.mp ha
      simpa using this
    exact Ideal.Quotient.eq.mpr h1
  let eκ : ResidueField O ≃+* ResidueField (AdicCompletion (maximalIdeal O) O) :=
    RingEquiv.ofBijective _ ⟨(ResidueField.map _).injective, hres⟩
  let eM : MvPowerSeries (Fin n) (ResidueField (AdicCompletion (maximalIdeal O) O)) ≃+*
      MvPowerSeries (Fin n) (ResidueField O) :=
    RingEquiv.ofRingHom (MvPowerSeries.map eκ.symm.toRingHom) (MvPowerSeries.map eκ.toRingHom)
      (by ext f n; simp) (by ext f n; simp)
  let α := eΦ.symm.trans eM
  refine ⟨α.toRingHom.comp (algebraMap O _), excGeneric_isLocalCompletion_ringEquiv hL α, fun i => ?_⟩
  have h2 : eΦ.symm (t' i) = MvPowerSeries.X i := by
    rw [RingEquiv.symm_apply_eq]
    exact (hΦX i).symm
  show eM (eΦ.symm (t' i)) = _
  rw [h2]
  simp [eM]

theorem excGeneric_map_maximalIdeal_ringEquiv {B B' : Type*} [CommRing B] [IsLocalRing B] [CommRing B']
    [IsLocalRing B'] (α : B ≃+* B') : (maximalIdeal B).map α = maximalIdeal B' := by
  ext y
  rw [Ideal.mem_map_of_equiv, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ hu
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    exact hx (by simpa using hu.map (α.symm : B' →+* B))
  · intro hy
    refine ⟨α.symm y, ?_, by simp⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hy (by simpa using hu.map (α : B →+* B'))

theorem excGeneric_rsp {R : Type u} [CommRing R] [IsRegularRing R] (y : Ideal R) [y.IsPrime] {h : ℕ}
    (z : Fin h → R) (hyz : y = Ideal.span (Set.range z)) (hh : y.height = h)
    (hC : IsRegularRing (R ⧸ y)) (x : Ideal R) [x.IsPrime] (hyx : y ≤ x) :
    ∃ (e : ℕ) (u : Fin e → Localization.AtPrime x),
      Ideal.span (Set.range (Sum.elim (fun j => algebraMap R (Localization.AtPrime x) (z j)) u)) =
        maximalIdeal (Localization.AtPrime x) ∧
      ringKrullDim (Localization.AtPrime x) = ((h + e : ℕ) : WithBot ℕ∞) := by
  classical
  haveI : IsDomain (Localization.AtPrime x) := IsRegularLocalRing.isDomain _
  let J : Ideal (Localization.AtPrime x) := y.map (algebraMap R (Localization.AtPrime x))
  have hdisj : Disjoint (x.primeCompl : Set R) (y : Set R) := by
    rw [Set.disjoint_left]
    intro a ha hay
    exact ha (hyx hay)
  haveI hJp : J.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint x.primeCompl _ y ‹_› hdisj
  let xb : Ideal (R ⧸ y) := x.map (Ideal.Quotient.mk y)
  haveI : xb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hyx)
  have hsub : Algebra.algebraMapSubmonoid (R ⧸ y) x.primeCompl = xb.primeCompl := by
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩ hq
      exact hr ((Ideal.mem_quotient_iff_mem hyx).mp hq)
    · intro hq
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨r, fun hr => hq ((Ideal.mem_quotient_iff_mem hyx).mpr hr), rfl⟩
  haveI : IsLocalization xb.primeCompl (Localization.AtPrime x ⧸ J) := hsub ▸ inferInstance
  let eL : Localization.AtPrime xb ≃ₐ[R ⧸ y] Localization.AtPrime x ⧸ J :=
    IsLocalization.algEquiv xb.primeCompl _ _
  haveI : IsRegularLocalRing (Localization.AtPrime xb) := hC.isRegularLocalRing_localization xb
  obtain ⟨e, ub, hdimL, hspanL⟩ :=
    IsRegularLocalRing.exists_span_eq_maximalIdeal (Localization.AtPrime xb)
  haveI : IsLocalRing (Localization.AtPrime x ⧸ J) :=
    IsLocalRing.of_surjective' (eL : Localization.AtPrime xb →+* _) eL.surjective
  let uQ : Fin e → Localization.AtPrime x ⧸ J := fun i => eL (ub i)
  have hspanQ : Ideal.span (Set.range uQ) = maximalIdeal (Localization.AtPrime x ⧸ J) := by
    have h1 : (maximalIdeal (Localization.AtPrime xb)).map (eL : Localization.AtPrime xb →+* _) =
        maximalIdeal (Localization.AtPrime x ⧸ J) := by
      exact excGeneric_map_maximalIdeal_ringEquiv eL.toRingEquiv
    rw [← h1, ← hspanL, Ideal.map_span, ← Set.range_comp]
    rfl
  have hdimQ : ringKrullDim (Localization.AtPrime x ⧸ J) = e := by
    rw [← ringKrullDim_eq_of_ringEquiv eL.toRingEquiv]
    exact hdimL
  choose u hu using fun i => Ideal.Quotient.mk_surjective (I := J) (uQ i)
  have hJspan : J = Ideal.span (Set.range fun j => algebraMap R (Localization.AtPrime x) (z j)) := by
    simp only [J, hyz, Ideal.map_span, ← Set.range_comp]
    rfl
  have hJle : J ≤ maximalIdeal (Localization.AtPrime x) := by
    rw [hJspan, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have : z j ∈ x := hyx (hyz ▸ Ideal.subset_span ⟨j, rfl⟩)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ x _).mpr this
  have hspanO : Ideal.span (Set.range (Sum.elim (fun j => algebraMap R (Localization.AtPrime x) (z j)) u)) =
      maximalIdeal (Localization.AtPrime x) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j | i, rfl⟩
      · exact hJle (hJspan ▸ Ideal.subset_span ⟨j, rfl⟩)
      · simp only [Sum.elim_inr]
        by_contra hne
        have hne' : u i ∉ maximalIdeal (Localization.AtPrime x) := hne
        have hunit : IsUnit (u i) := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hne'
          exact hne'
        have h2 := hunit.map (Ideal.Quotient.mk J)
        rw [hu i] at h2
        have h3 : uQ i ∈ maximalIdeal (Localization.AtPrime x ⧸ J) :=
          hspanQ ▸ Ideal.subset_span ⟨i, rfl⟩
        exact h3 h2
    · intro m hm
      have h1 : Ideal.Quotient.mk J m ∈ maximalIdeal (Localization.AtPrime x ⧸ J) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu'
        obtain ⟨v, hv⟩ := hu'.exists_right_inv
        obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
        rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq] at hv
        have h4 : m * v - 1 ∈ maximalIdeal (Localization.AtPrime x) := hJle hv
        have h5 : m * v ∈ maximalIdeal (Localization.AtPrime x) := Ideal.mul_mem_right _ _ hm
        have h6 : (1 : Localization.AtPrime x) ∈ maximalIdeal (Localization.AtPrime x) := by
          have := Ideal.sub_mem _ h5 h4
          simpa using this
        exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr h6)
      rw [← hspanQ] at h1
      have h2 : Ideal.span (Set.range uQ) = (Ideal.span (Set.range u)).map (Ideal.Quotient.mk J) := by
        rw [Ideal.map_span, ← Set.range_comp]
        congr 2
        funext i
        exact (hu i).symm
      rw [h2, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, hJspan] at h1
      rw [Set.Sum.elim_range, Ideal.span_union, sup_comm]
      exact h1
  refine ⟨e, u, hspanO, le_antisymm ?_ ?_⟩
  · refine (ringKrullDim_le_spanFinrank_maximalIdeal (Localization.AtPrime x)).trans ?_
    rw [← hspanO]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := Localization.AtPrime x)
      (Set.finite_range (Sum.elim (fun j => algebraMap R (Localization.AtPrime x) (z j)) u))
    have h2 : (Set.range (Sum.elim (fun j => algebraMap R (Localization.AtPrime x) (z j)) u)).ncard ≤
        h + e := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      simp [Set.ncard_univ]
    exact_mod_cast h1.trans h2
  · have h1 := height_add_ringKrullDim_quotient_le J
    rw [IsLocalization.height_map_of_disjoint x.primeCompl y hdisj, hh, hdimQ] at h1
    exact_mod_cast h1

theorem excGeneric_exists_identification {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [CharP R p] [IsRegularRing R] (hR : IsExcellentRing R) (y : Ideal R) [y.IsPrime] {h : ℕ}
    (z : Fin h → R) (hyz : y = Ideal.span (Set.range z)) (hh : y.height = h)
    (hC : IsRegularRing (R ⧸ y)) (x : Ideal R) [x.IsPrime] (hyx : y ≤ x) :
    ∃ (e : ℕ) (ψ : Localization.AtPrime x →+* MvPowerSeries (Fin h ⊕ Fin e) x.ResidueField),
      LocalInvariant.IsLocalCompletion ψ ∧
      (∀ j, ψ (algebraMap R (Localization.AtPrime x) (z j)) = MvPowerSeries.X (Sum.inl j)) ∧
      ringKrullDim (Localization.AtPrime x) = ((h + e : ℕ) : WithBot ℕ∞) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨e, u, hspan, hdim⟩ := excGeneric_rsp y z hyz hh hC x hyx
  haveI : IsDomain (Localization.AtPrime x) := IsRegularLocalRing.isDomain _
  haveI : CharP (Localization.AtPrime x) p := by
    have h0 := congrArg (algebraMap R (Localization.AtPrime x)) (CharP.cast_eq_zero R p)
    rw [map_natCast, map_zero] at h0
    exact (CharP.charP_iff_prime_eq_zero hp).mpr h0
  let f : Fin h ⊕ Fin e → Localization.AtPrime x :=
    Sum.elim (fun j => algebraMap R (Localization.AtPrime x) (z j)) u
  have hspan' : Ideal.span (Set.range (f ∘ finSumFinEquiv.symm)) =
      maximalIdeal (Localization.AtPrime x) := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact hspan
  obtain ⟨ψ0, hψ0, hψ0X⟩ := excGeneric_completion_ident (p := p) (f ∘ finSumFinEquiv.symm) hspan' hdim
  let α := (MvPowerSeries.renameEquiv (IsLocalRing.ResidueField (Localization.AtPrime x))
    (finSumFinEquiv.symm : Fin (h + e) ≃ Fin h ⊕ Fin e)).toRingEquiv
  refine ⟨e, α.toRingHom.comp ψ0, excGeneric_isLocalCompletion_ringEquiv hψ0 α, fun j => ?_, hdim⟩
  have h1 : ψ0 (algebraMap R (Localization.AtPrime x) (z j)) =
      MvPowerSeries.X (finSumFinEquiv (Sum.inl j)) := by
    have := hψ0X (finSumFinEquiv (Sum.inl j))
    simpa [f] using this
  simp only [RingHom.comp_apply, h1]
  show MvPowerSeries.renameEquiv _ _ _ = _
  simp [MvPowerSeries.renameEquiv_apply, MvPowerSeries.rename_X]

end Excellent

end LargeCharacteristic

end
