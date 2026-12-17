import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.ChartGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.SupportComplementCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.GradedIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.SectionNonZeroDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpanOfCharts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.mem_weightSpan_of_sum {X W : Scheme.{u}} {π : W ⟶ X} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {O : X.Opens} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O)
    {V : W.Opens} {U0 : X.affineOpens} (hU0 : U0 ∈ g.St) (lV : π ⁻¹ᵁ U0.1 ≤ V)
    (hmax : V ⊓ π ⁻¹ᵁ O ≤ π ⁻¹ᵁ U0.1) (c : Γ(W, V)) (T : Finset ℤ) (cm : ℤ → Γ(W, V))
    (hcm : ∀ m, ∃ sm ∈ g.wt U0 m, π.app U0.1 sm = W.presheaf.map (homOfLE lV).op (cm m))
    (hc : c = ∑ m ∈ T, cm m) : c ∈ ⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V m := by
  subst hc
  refine AddSubgroup.sum_mem _ fun m _ => AddSubgroup.mem_iSup_of_mem m ?_
  intro U'' hU'' o'' l''
  have hle : U''.1 ≤ U0.1 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.le_of_preimage_le H o'' ((le_inf l'' (π.preimage_mono o'')).trans hmax)
  obtain ⟨sm, hsm, esm⟩ := hcm m
  refine ⟨X.presheaf.map (homOfLE hle).op sm, H.grading_ok.2.2.2.1 U0 hU0 U'' hU'' hle m sm hsm, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_restrict, esm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict]

section
variable {X W B : Scheme.{u}} {b : B ⟶ X} {ν : W ⟶ B} {I : X.IdealSheafData} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {U : X.affineOpens}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.exists_chartRingHom_eq_of_isIntegral (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I)) (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b I U) {a : Γ(X, U.1)}
    (ha : a ∈ I.ideal U) [IsFinite ν] (hWn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W) [IsReduced W] (UB : B.Opens) (hiso : IsIso (ν ∣_ UB))
    (hdense : Dense ((ν ⁻¹ᵁ UB : W.Opens) : Set W)) {v : Γ(X, X.basicOpen a)} (hv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a * v = 1)
    (z : Γ(X, X.basicOpen a)) (hz : IsIntegral (Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v)) z) :
    ∃ c', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha c' = z := by
  have hloc := U.2.isLocalization_basicOpen a
  obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers a) z
  have hx' : z * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a ^ n = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a x := by rw [map_pow] at hx; exact hx
  set xW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction DB a ((ν ≫ b).app U.1 x) with hxW
  set aW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction DB a ((ν ≫ b).app U.1 a) with haW
  have hρx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha xW = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_pullback H DB ha x
  have hρa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha aW = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_pullback H DB ha a
  have hnzd : aW ∈ nonZeroDivisors Γ(W, ν ⁻¹ᵁ DB.Bc a) := by
    rw [haW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction_app]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.app_mem_nonZeroDivisors ν UB hiso hdense (DB.aff a ha) _ (DB.nzd a ha)
  obtain ⟨p, hp, hpz⟩ := hz
  set N := p.natDegree
  have hrel : z ^ N + ∑ i ∈ Finset.range N, ((p.coeff i : Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v)) : Γ(X, X.basicOpen a)) *
      z ^ i = 0 := by
    rw [hp.as_sum] at hpz
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C] at hpz
    exact hpz
  have hcf : ∀ i, ∃ c, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha c = ((p.coeff i : Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v)) : Γ(X, X.basicOpen a)) :=
    fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.closure_chartGenerators_le_range H DB ha hv (p.coeff i).2
  choose cf hcf using hcf
  have hE : xW ^ N + ∑ i ∈ Finset.range N, cf (N - (N - i)) * aW ^ (n * (N - i)) * xW ^ i = 0 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_injective H DB ha
    rw [map_zero, map_add, map_sum, map_pow, hρx, ← hx']
    have e : ∀ i ∈ Finset.range N, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha (cf (N - (N - i)) * aW ^ (n * (N - i)) * xW ^ i) =
        ((p.coeff i : Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v)) : Γ(X, X.basicOpen a)) * z ^ i * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a ^ n) ^ N := by
      intro i hi
      have hi' : i ≤ N := (Finset.mem_range.mp hi).le
      rw [Nat.sub_sub_self hi', map_mul, map_mul, map_pow, map_pow, hcf, hρa, hρx, ← hx']
      have : n * N = n * (N - i) + n * i := by rw [← mul_add, Nat.sub_add_cancel hi']
      rw [← pow_mul, this, pow_add, mul_pow, ← pow_mul]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, mul_pow, ← add_mul, hrel, zero_mul]
  obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.dvd_of_integral_equation_of_normal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegrallyClosed_localization_sections_of_isNormalScheme hWn ((DB.aff a ha).preimage ν)) aW hnzd xW n N
    (fun j => cf (N - j)) hE
  refine ⟨y, ?_⟩
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a ^ n * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha y = z * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a ^ n := by
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a ^ n * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha (aW ^ n * y) := by rw [map_mul, map_pow, hρa]
      _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a x := by rw [hy, hρx]
      _ = z * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a ^ n := hx'.symm
  calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha y * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a * v) ^ n := by rw [hv, one_pow, mul_one]
    _ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a ^ n * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha y) * v ^ n := by ring
    _ = z * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a * v) ^ n := by rw [e1]; ring
    _ = z := by rw [hv, one_pow, mul_one]

end

section
variable {X W B : Scheme.{u}} {b : B ⟶ X} {ν : W ⟶ B} {I : X.IdealSheafData} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {U : X.affineOpens}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chart_mem_gradedOpens (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I)) [IsFinite ν] (hWn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W) [IsReduced W] (UB : B.Opens)
    (hiso : IsIso (ν ∣_ UB)) (hdense : Dense ((ν ⁻¹ᵁ UB : W.Opens) : Set W))
    (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g I) (hU : U ∈ g.St) (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b I U) {a : Γ(X, U.1)}
    (ha : a ∈ I.ideal U) {d : ℤ} (had : a ∈ g.wt U d) :
    (⟨ν ⁻¹ᵁ DB.Bc a, (DB.aff a ha).preimage ν⟩ : W.affineOpens) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I) := by
  have hUa : X.affineBasicOpen a ∈ g.St := H.grading_ok.2.2.2.2 U hU d a had
  refine ⟨⟨U, hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.preimage_chart_le_preimage DB a⟩, ?_, ?_⟩
  · intro x hx hxO
    exact ⟨X.affineBasicOpen a, hUa, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpen_le_supportComplement ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.preimage_basicOpen_le_chart DB ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.preimage_chart_inf_le DB ha ⟨hx, hxO⟩⟩
  · intro c
    let 𝒜 : ℤ → AddSubgroup Γ(X, X.basicOpen a) := fun m => g.wt (X.affineBasicOpen a) m
    have hi𝒜 : DirectSum.IsInternal 𝒜 := (H.grading_ok.2.2.1 _ hUa).1
    have hm𝒜 : SetLike.GradedMonoid 𝒜 := (H.grading_ok.2.2.1 _ hUa).2
    let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal 𝒜 hi𝒜 hm𝒜
    let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal (g.wt U) (H.grading_ok.2.2.1 _ hU).1 (H.grading_ok.2.2.1 _ hU).2
    have hloc := U.2.isLocalization_basicOpen a
    have hunit : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a a) := IsLocalization.Away.algebraMap_isUnit a
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    have hgr : ∀ j, ∀ x ∈ g.wt U j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a x ∈ 𝒜 j :=
      fun j x hx => H.grading_ok.2.2.2.1 U hU _ hUa (X.basicOpen_le a) j x hx
    have hvd : v ∈ 𝒜 (-d) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.inv_mem_of_mem_of_mul_eq_one 𝒜 hi𝒜 hm𝒜 (hgr d a had) hv
    have hG : ∀ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v, ∀ m, GradedRing.proj 𝒜 m z ∈ Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v) := by
      rintro z (⟨x, rfl⟩ | ⟨k, hk, rfl⟩) m
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_map (g.wt U) 𝒜 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a) hgr x m]
        exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mul_right 𝒜 hvd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_map (g.wt U) 𝒜 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrictToBasicOpen a) hgr]
        exact Subring.subset_closure (Or.inr ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem_ideal (g.wt U) (I.ideal U) (hI U hU) hk _, rfl⟩)
    have hcl : ∀ {x}, x ∈ Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v) → ∀ m,
        GradedRing.proj 𝒜 m x ∈ Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v) :=
      fun hx m => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem_closure 𝒜 _ hG hx m
    have hm : ∀ m, ∃ c', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha c' = GradedRing.proj 𝒜 m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha c) := by
      intro m
      have hint := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.integral_closure_graded (Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartGenerators I a v)) Γ(X, X.basicOpen a)
        𝒜 (fun r m => ⟨⟨_, hcl r.2 m⟩, by rw [← GradedRing.proj_apply]; rfl⟩)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_isIntegral H DB ha hv c) m
      rw [← GradedRing.proj_apply] at hint
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.exists_chartRingHom_eq_of_isIntegral H DB ha hWn UB hiso hdense hv _ hint
    choose cm hcm using hm
    obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, ∑ m ∈ T, GradedRing.proj 𝒜 m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha c) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha c :=
      ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj _ _⟩
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.mem_weightSpan_of_sum H hUa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.preimage_basicOpen_le_chart DB ha) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.preimage_chart_inf_le DB ha) c T cm (fun m => ?_) ?_
    · refine ⟨GradedRing.proj 𝒜 m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom H DB ha c), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 _ _, ?_⟩
      rw [← hcm m]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_chartRingHom H DB ha _
    · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chartRingHom_injective H DB ha
      rw [map_sum, ← hT]
      exact Finset.sum_congr rfl fun m _ => (hcm m).symm

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpanOfCharts
