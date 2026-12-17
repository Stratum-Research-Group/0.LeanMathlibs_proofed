import Foliation.AllRanks.Local.Uniformization.RankOneCoarsening
import Foliation.AllRanks.Local.Assembly.AllRanksProved
import Foliation.Curves.GlobalStep.DivisorialIsIzumiDivisorial
import Foliation.AllRanks.Local.Slicing.KummerSubfieldHolds

universe u

namespace Foliation.AllRanks.Local.Uniformization

open IsLocalRing Statement.RationalCharts Curves.Local.Derivations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

variable {k : Type u} [Field k] [CharZero k]

section K

variable {K : Type u} [Field K] [Algebra k K]

omit [CharZero k] in
theorem isUnitIn_of_mul {V : Subalgebra k K} {a x : K} (ha : a ∈ V) (hx : x ∈ V) (h : IsUnitIn V (a * x)) : IsUnitIn V a := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.2.1
  have hx0 : x ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨ha, ha0, ?_⟩
  have : a⁻¹ = x * (a * x)⁻¹ := by field_simp
  rw [this]; exact mul_mem hx h.2.2

theorem exists_ultrametric_place_of_mem_spec {A R V : Subalgebra k K} (hA : IsAffineChart A) (hR : R ∈ spec A) (hV : IsValuationSubalgebra V) (hAV : A ≤ V)
    (hm : nonUnits R ⊆ nonUnits V) (hnd : ∃ a ∈ A, a ∈ nonUnits V ∧ IsUnitIn R a) :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω) (φ : R →ₐ[k] Ω),
      (∀ x : R, φ x = 0 ↔ ¬ IsUnitIn R x) ∧ (∀ x : R, (x : K) ∈ V → ‖φ x‖ ≤ 1) ∧ (∀ x : R, ‖φ x‖ < 1 → (x : K) ∈ nonUnits V) ∧
      IsCompletedAlgClosureSetup (IntermediateField.adjoin k (φ '' {x | (x : K) ∈ A})) := by
  classical
  have hB := subalgebraSpectrumProperties k
  obtain ⟨hloc, hAR, hfrac⟩ := hB.spec_iff.1 hR
  haveI : IsLocalRing R := hB.loc_iff.1 hloc
  have hVl := (hB.val hV).1
  let κ := ResidueField R
  let π : R →ₐ[k] κ := IsScalarTower.toAlgHom k R κ
  have hπ0 : ∀ x : R, π x = 0 ↔ ¬ IsUnitIn R x := fun x => (residue_eq_zero_iff x).trans (not_congr (hB.isU_iff x).symm)
  have hπs : Function.Surjective π := residue_surjective
  have hinv : ∀ (x : R) (h : IsUnitIn R x), π ⟨(x : K)⁻¹, h.2.2⟩ = (π x)⁻¹ := fun x h =>
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, ← map_one π]; exact congrArg π (Subtype.ext (mul_inv_cancel₀ h.2.1)))
  let Vb : ValuationSubring κ :=
    { toSubring := (V.comap R.val).toSubring.map π.toRingHom
      mem_or_inv_mem' := fun y => by
        obtain ⟨x, rfl⟩ := hπs y
        by_cases hx : IsUnitIn R x
        · exact (hV x).imp (fun h => ⟨x, h, rfl⟩) fun h => ⟨⟨_, hx.2.2⟩, h, hinv x hx⟩
        · exact Or.inl ⟨x, (hm ⟨x.2, hx⟩).1, rfl⟩ }
  let ψ : A →ₐ[k] κ := π.comp (Subalgebra.inclusion hAR)
  haveI : IsNoetherianRing A := (hB.chart hA).1
  haveI : IsNoetherianRing ψ.toRingHom.range :=
    isNoetherianRing_of_surjective A _ ψ.toRingHom.rangeRestrict ψ.toRingHom.rangeRestrict_surjective
  have hBf : ∀ y : κ, ∃ a ∈ ψ.toRingHom.range, ∃ b ∈ ψ.toRingHom.range, b ≠ 0 ∧ y = a / b := by
    intro y
    obtain ⟨x, rfl⟩ := hπs y
    obtain ⟨a, ha, b, hb, hu, e⟩ := hfrac x x.2
    have hb0 : π ⟨b, hAR hb⟩ ≠ 0 := fun h => (hπ0 _).1 h hu
    refine ⟨_, ⟨⟨a, ha⟩, rfl⟩, _, ⟨⟨b, hb⟩, rfl⟩, hb0, (eq_div_iff hb0).2 ?_⟩
    rw [← map_mul]
    exact congrArg π (Subtype.ext (by show (x : K) * b = a; rw [e, div_mul_cancel₀ _ hu.2.1]))
  have hVb : Vb ≠ ⊤ := by
    obtain ⟨a, ha, haV, hu⟩ := hnd
    intro h
    obtain ⟨x, hx, e⟩ : (π ⟨a, hAR ha⟩)⁻¹ ∈ Vb := h ▸ ValuationSubring.mem_top _
    have ha0 : π ⟨a, hAR ha⟩ ≠ 0 := fun h => (hπ0 _).1 h hu
    have h1 : π (1 - ⟨a, hAR ha⟩ * x) = 0 := by
      rw [map_sub, map_one, map_mul, show π x = _ from e, mul_inv_cancel₀ ha0, sub_self]
    rcases hVl (a * x) (mul_mem haV.1 hx) with h2 | h2
    · exact haV.2 (isUnitIn_of_mul haV.1 hx h2)
    · exact (hm ⟨(1 - ⟨a, hAR ha⟩ * x : R).2, (hπ0 _).1 h1⟩).2 h2
  obtain ⟨W, hVW, hW, hmax⟩ := exists_maximal_ne_top_valuationSubring_ge ψ.toRingHom.range hBf Vb
    (by rintro _ ⟨a, rfl⟩; exact ⟨⟨a, hAR a.2⟩, hAV a.2, rfl⟩) hVb
  obtain ⟨ν, hnt, hν⟩ := exists_realAddValuation_of_maximal_ne_top W hW hmax
  haveI : Fact (∃ f : κ, f ≠ 0 ∧ ν f ≠ 0) := ⟨hnt⟩
  haveI : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  letI : Algebra k (CompletedAlgClosure ν) := RingHom.toAlgebra ((toCompletedAlgClosure ν).comp (algebraMap k κ))
  let ι : κ →ₐ[k] CompletedAlgClosure ν := { toCompletedAlgClosure ν with commutes' := fun _ => rfl }
  have hnorm : ∀ a : κ, ‖ι a‖ = expNegWithTop (ν a) := fun a => norm_toCompletedAlgClosure ν a
  have hle : ∀ x : R, (x : K) ∈ V → ‖ι (π x)‖ ≤ 1 := fun x hx => by
    rw [hnorm]
    exact (expNegWithTop_antitone (hν _ (hVW ⟨x, hx, rfl⟩))).trans_eq (by
      rw [show (0 : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) from rfl, expNegWithTop_coe, neg_zero, Real.exp_zero])
  have hmem : ∀ y : κ, ι y ∈ IntermediateField.adjoin k ((ι.comp π) '' {x | (x : K) ∈ A}) := fun y => by
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, -, rfl⟩ := hBf y
    rw [map_div₀]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨⟨a, hAR a.2⟩, a.2, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨⟨b, hAR b.2⟩, b.2, rfl⟩)
  refine ⟨CompletedAlgClosure ν, inferInstance, inferInstance, inferInstance, ι.comp π,
    fun x => (map_eq_zero_iff _ ι.toRingHom.injective).trans (hπ0 x), hle, fun x hx => ?_, ?_, fun c hc => ?_, ?_,
    inferInstance, inferInstance, ?_⟩
  · by_cases hu : IsUnitIn R x
    · have hi : (x : K)⁻¹ ∉ V := fun hi => by
        have h1 := hle ⟨_, hu.2.2⟩ hi
        have h0 : ι (π x) ≠ 0 := fun h => (hπ0 x).1 (ι.toRingHom.injective (h.trans (map_zero _).symm)) hu
        rw [hinv x hu, map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.2 h0)] at h1
        exact absurd hx (not_lt.2 h1)
      exact ⟨(hV x).resolve_right hi, fun h => hi h.2.2⟩
    · exact hm ⟨x.2, hu⟩
  · obtain ⟨s, hs⟩ := (Subalgebra.fg_top A).2 hA.1
    refine ⟨s.image (ι.comp ψ), le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)⟩
    · intro z hz
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
      exact hmem _
    · rintro _ ⟨x, hx, rfl⟩
      have h1 : (ι.comp ψ) ⟨x, hx⟩ ∈ (Algebra.adjoin k (s : Set A)).map (ι.comp ψ) := ⟨_, hs ▸ trivial, rfl⟩
      rw [AlgHom.map_adjoin, ← Finset.coe_image] at h1
      exact IntermediateField.algebra_adjoin_le_adjoin k _ h1
  · have h1 := hle (algebraMap k R c) (V.algebraMap_mem c)
    have h2 := hle (algebraMap k R c⁻¹) (V.algebraMap_mem c⁻¹)
    rw [AlgHom.commutes, AlgHom.commutes] at h1 h2
    rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero _).2 hc))] at h2
    exact le_antisymm h1 h2
  · obtain ⟨f, hf0, hf⟩ := hnt
    refine ⟨ι f, hmem f, (map_ne_zero_iff _ ι.toRingHom.injective).mpr hf0, ?_⟩
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp fun h => hf0 ((AddValuation.top_iff ν).mp h)
    have hr0 : r ≠ 0 := by rintro rfl; exact hf (by rw [← hr]; rfl)
    rw [hnorm, ← hr, expNegWithTop_coe, Ne, Real.exp_eq_one_iff, neg_eq_zero]
    exact hr0
  · refine (denseRange_algClosureInValuationCompletion ν).mono ?_
    rintro _ ⟨e, rfl⟩
    obtain ⟨p, hp0, hp⟩ := exists_polynomial_of_algClosureInValuationCompletion ν e
    rw [SetLike.mem_coe, mem_relAlgClosure_iff_isAlgebraic]
    let φ : WithValuationNorm ν →+* IntermediateField.adjoin k ((ι.comp π) '' {x | (x : K) ∈ A}) :=
      ((toCompletedAlgClosure ν).codRestrict _ hmem : κ →+* _)
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp

theorem exists_chart_of_nonUnits_subset {A y V : Subalgebra k K} (hA : IsAffineChart A) (hy : IsPoint y) (hV : IsValuationSubalgebra V) (hAV : A ≤ V) (hAy : A ≤ y)
    (hm : nonUnits y ⊆ nonUnits V) : ∃ A', IsAffineChart A' ∧ A ≤ A' ∧ A' ≤ V ∧ y ∈ spec A' := by
  classical
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hB := subalgebraSpectrumProperties k
  obtain ⟨hyl, hyn, -⟩ := hB.pt hy
  obtain ⟨A₁, hA₁, hy₁⟩ := hy
  obtain ⟨-, hA₁y, hfr⟩ := hB.spec_iff.1 hy₁
  obtain ⟨s, hs⟩ := hA₁.1
  obtain ⟨c, hc, hsp⟩ := (hB.val hV).2.2 (insert 1 (s : Set K)) (s.finite_toSet.insert 1) ⟨1, Or.inl rfl⟩
  have hdiv : ∀ t ∈ insert 1 (s : Set K), ∃ v ∈ V, t = v * c := fun t ht => by
    have : t ∈ spanIn V {c} := hsp ▸ Submodule.subset_span ht
    obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨v, v.2, hv.symm⟩
  have hTy : ∀ t ∈ insert 1 (s : Set K), t ∈ A₁ := by
    rintro t (rfl | ht)
    · exact one_mem _
    · exact hs ▸ Algebra.subset_adjoin ht
  obtain ⟨v1, hv1, e1⟩ := hdiv 1 (Or.inl rfl)
  have hc0 : c ≠ 0 := right_ne_zero_of_mul_eq_one e1.symm
  have hcu : IsUnitIn y c := by
    by_contra h
    have h1 := hm ⟨hA₁y (hTy c hc), h⟩
    exact h1.2 ⟨h1.1, hc0, by rw [← eq_inv_of_mul_eq_one_left e1.symm]; exact hv1⟩
  obtain ⟨s0, hs0⟩ := hA.1
  let B := Algebra.adjoin k ((A : Set K) ∪ (fun t => t / c) '' insert 1 (s : Set K))
  have hAB : A ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hBfg : B.FG := by
    refine ⟨s0 ∪ (insert 1 s).image fun t => t / c, ?_⟩
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_insert, Algebra.adjoin_union, hs0]
    simp only [B, Algebra.adjoin_union, Algebra.adjoin_eq]
  have hch := (normalizationFinite k hBfg fun x => by
    obtain ⟨a, ha, b, hb, h⟩ := hA.2.1 x
    exact ⟨a, hAB ha, b, hAB hb, h⟩).1
  have hBn : B ≤ normalization B := fun x hx =>
    Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))
  have hup : ∀ S : Subalgebra k K, IsNormal S → B ≤ S → normalization B ≤ S := fun S hS h =>
    Algebra.adjoin_le fun x hx => hS x (by
      letI : Algebra B S := (Subalgebra.inclusion h).toRingHom.toAlgebra
      haveI : IsScalarTower B S K := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact IsIntegral.tower_top hx)
  have hBV : B ≤ V := Algebra.adjoin_le (by
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact hAV hx
    · obtain ⟨v, hv, rfl⟩ := hdiv t ht
      simpa [hc0] using hv)
  have hBy : B ≤ y := Algebra.adjoin_le (by
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact hAy hx
    · show t / c ∈ y
      rw [div_eq_mul_inv]; exact mul_mem (hA₁y (hTy t ht)) hcu.2.2)
  have hci : c⁻¹ ∈ B := Algebra.subset_adjoin (Or.inr ⟨1, Or.inl rfl, one_div c⟩)
  have hpow : ∀ a ∈ A₁, ∃ N : ℕ, a * c⁻¹ ^ N ∈ B := by
    intro a ha
    rw [← hs] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1, Algebra.subset_adjoin (Or.inr ⟨x, Or.inr hx, by simp [div_eq_mul_inv]⟩)⟩
    | algebraMap r => exact ⟨0, by simp⟩
    | add x z _ _ h1 h2 =>
      obtain ⟨n, h1⟩ := h1
      obtain ⟨m, h2⟩ := h2
      exact ⟨n + m, by convert add_mem (mul_mem h1 (pow_mem hci m)) (mul_mem h2 (pow_mem hci n)) using 1; ring⟩
    | mul x z _ _ h1 h2 =>
      obtain ⟨n, h1⟩ := h1
      obtain ⟨m, h2⟩ := h2
      exact ⟨n + m, by convert mul_mem h1 h2 using 1; ring⟩
  refine ⟨_, hch, hAB.trans hBn, hup V (hB.val hV).2.1 hBV, hB.spec_iff.2 ⟨hyl, hup y hyn hBy, fun x hx => ?_⟩⟩
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hfr x hx
  obtain ⟨n, h1⟩ := hpow a ha
  obtain ⟨m, h2⟩ := hpow b hb
  have hcn : c⁻¹ ^ (n + m) ≠ 0 := pow_ne_zero _ (inv_ne_zero hc0)
  refine ⟨a * c⁻¹ ^ (n + m), hBn (by convert mul_mem h1 (pow_mem hci m) using 1; ring), b * c⁻¹ ^ (n + m),
    hBn (by convert mul_mem h2 (pow_mem hci n) using 1; ring),
    ⟨mul_mem hu.1 (pow_mem hcu.2.2 _), mul_ne_zero hu.2.1 hcn, ?_⟩, (mul_div_mul_right _ _ hcn).symm⟩
  rw [mul_inv, inv_pow, inv_inv]
  exact mul_mem hu.2.2 (pow_mem hcu.1 _)

omit [CharZero k] in
theorem ringKrullDim_lt_of_mem_spec_of_isUnitIn {R y : Subalgebra k K} (hy : IsPoint y) (hR : R ∈ spec y) {g : K} (hg : g ∈ nonUnits y) (hu : IsUnitIn R g) :
    ringKrullDim R < ringKrullDim y := by
  have hB := subalgebraSpectrumProperties k
  obtain ⟨hyl, -, -, hno, -⟩ := hB.pt hy
  haveI : IsLocalRing y := hB.loc_iff.1 hyl
  have hle := (hB.spec_iff.1 hR).2.1
  obtain ⟨p, hp, hmem, -, hloc⟩ := hB.atPrime hle hR
  letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p R, ← maximalIdeal_height_eq_ringKrullDim]
  refine WithBot.coe_lt_coe.2 (Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne (le_maximalIdeal hp.ne_top) fun h => ?_))
  have : (⟨g, hg.1⟩ : y) ∈ p := h ▸ fun hunit => hg.2 ((hB.isU_iff ⟨g, hg.1⟩).2 hunit)
  exact (hmem _).1 this hu

end K

end Foliation.AllRanks.Local.Uniformization
