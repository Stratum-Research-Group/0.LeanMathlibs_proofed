import Desingularization.LogResolution.IsometricExtensions.CoefficientsInSubring
import Desingularization.LogResolution.IsometricExtensions.ContinuousRingHomExtension
import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTower
import Desingularization.LogResolution.IsometricExtensions.SeparableMonomialExpansion
import Desingularization.LogResolution.IsometricExtensions.FiniteDimensionalCoeffBound
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {p : ℕ}
  [Fact p.Prime] [CharP H p]

theorem isSeparable_and_exists_unique_pPow_basis_expansion (hPB : AlmostOrthonormalPBasisOfTaylorBound.{u} p) (hTay : ExistsUniqueTaylorMap.{u} p) (hN : UltrametricInverseFunction.{u}) {Om : Subfield H}
    (hroot : ∀ n : ℕ, 0 < n → ∀ c : Om, ∃ d : Om, d ^ n = c)
    {j : ℕ} {x : Fin j → H} {l : ℝ} (hg : IsGaussPoint Om l x) (hl0 : 0 < l) (hl1 : l < 1)
    {lam : H} (hlamO : lam ∈ Om) (hlaml : ‖lam‖ = l)
    (H₀ : Subfield H) (hH₀ : (H₀ : Set H) = closure (Om ⊔ Subfield.closure (Set.range x) : Subfield H))
    (e : Fin j → H) (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) (F : IntermediateField H₀ H) [FiniteDimensional H₀ F]
    [Algebra.IsSeparable H₀ F] (heF : ∀ m, e m ∈ F)
    (U : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) (hUO : ∀ m, CoeffsMem Om (U m)) (hUi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U m))
    (hUx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (U m) = x m) (hlin : jacobianAtOrigin (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m)) ≠ 0)
    (a : Fin j → H) (haO : ∀ m, a m ∈ Om) (hfa : ∀ m, ‖a m + e m‖ ≤ 1)
    (H₁ : Subfield H) (hH₁ : H₁ = H₀ ⊔ Subfield.closure (Set.range e)) :
    (∀ m, IsSeparable H₀ (e m)) ∧ IsClosed (H₁ : Set H) ∧
    ∀ (ν : ℝ) (b : ℕ), 0 < ν → ν < l → ∀ y ∈ H₁, ∃! c : (Fin j → Fin (p ^ b)) → H₁,
      y = ∑ I, (∏ m, (a m + e m) ^ (I m : ℕ)) * (c I : H) ^ p ^ b ∧
        ∀ I, ‖c I‖ ^ p ^ b ≤ ν⁻¹ ^ (j * p ^ b) * ‖y‖ := by
  classical
  have hp := (Fact.out : p.Prime)
  have hOmp : CharP Om p := RingHom.charP Om.subtype Subtype.val_injective p
  have hH₀p : CharP H₀ p := RingHom.charP H₀.subtype Subtype.val_injective p
  have hperf : ∀ c : Om, ∃ d : Om, d ^ p = c := hroot p hp.pos
  have hOmH₀ : ∀ c ∈ Om, c ∈ H₀ := fun c hc => by
    rw [← SetLike.mem_coe, hH₀]; exact subset_closure (le_sup_left (a := Om) hc)
  have hxH₀ : ∀ m, x m ∈ H₀ := fun m => by
    rw [← SetLike.mem_coe, hH₀]
    exact subset_closure (le_sup_right (a := Om) (Subfield.subset_closure ⟨m, rfl⟩))
  have hH₀c : IsClosed (H₀ : Set H) := by rw [hH₀]; exact isClosed_closure
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlaml; linarith
  have hK1 : ∃ c ∈ H₀, 0 < ‖c‖ ∧ ‖c‖ < 1 := ⟨lam, hOmH₀ _ hlamO, by rw [hlaml]; exact hl0, by
    rw [hlaml]; exact hl1⟩
  have hu : ∀ m, x m / lam ∈ H₀ := fun m => div_mem (hxH₀ m) (hOmH₀ _ hlamO)
  have hopb := isOrthonormalPBasis_div_of_isGaussPoint hg hl0 hperf hlamO hlaml H₀ hH₀ hu
  obtain ⟨T₀, hT₀, -⟩ := hTay (↥H₀) (Fin j) (fun m => ⟨x m / lam, hu m⟩) hopb
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le he
  have hadm := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst (P := H) hρ1.le hρ
  have hRi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m)) := fun m =>
    ArtinSchreierTower.hasIntegralCoeffs_of_supNorm_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hρ0 hρ1.le (ArtinSchreierTower.HasIntegralCoeffs.hasBoundedCoeffs (hUi m)))
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hadm hρ0 hρ1.le (ArtinSchreierTower.HasIntegralCoeffs.hasBoundedCoeffs (hUi m))).trans
        (ArtinSchreierTower.HasIntegralCoeffs.supNorm_le_one (hUi m)))
  set Ξ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m) - C (x m) with hΞ
  have hΞ0 : ∀ m, constantCoeff (Ξ m) = 0 := fun m => by
    rw [hΞ, map_sub, constantCoeff_comp_translateSubst, hUx, constantCoeff_C, sub_self]
  have hΞi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Ξ m) := fun m I => by
    by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, hΞ0, norm_zero]; exact zero_le_one
    · rw [hΞ, map_sub, coeff_C, if_neg hI, sub_zero]; exact hRi m I
  set φ₀ := substInvScaledComp H₀ T₀ lam Ξ hΞ0 with hφ₀
  have hφ₀c : ∀ y, constantCoeff (φ₀ y) = (y : H) := fun y => by
    rw [hφ₀, constantCoeff_substInvScaledComp, hT₀.const]
  have hbound : ∀ ν : ℝ, 0 < ν → ν ≤ l → ∀ y J, ‖coeff J (φ₀ y)‖ * ν ^ J.degree ≤ ‖y‖ :=
    fun ν hν hνl y J => norm_coeff_substInvScaledComp_mul_pow_le H₀ T₀ lam Ξ hΞ0 hT₀.le hΞi hlaml hl0 hν hνl (hνl.trans hl1.le) y J
  have hcont : ∀ J, Continuous fun y => coeff J (φ₀ y) := by
    intro J
    let g : H₀ →+ H := (coeff J : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H →ₗ[H] H).toAddMonoidHom.comp φ₀.toAddMonoidHom
    have hl2 : 0 < l / 2 := by linarith
    refine AddMonoidHomClass.continuous_of_bound g ((l / 2) ^ J.degree)⁻¹ fun y => ?_
    have := hbound (l / 2) hl2 (by linarith) y J
    rw [← le_div_iff₀ (pow_pos hl2 _), div_eq_mul_inv, mul_comm] at this
    exact this
  have hT₀Om : ∀ ω (hω : ω ∈ Om), T₀ ⟨ω, hOmH₀ ω hω⟩ = C ⟨ω, hOmH₀ ω hω⟩ := by
    intro ω hω
    have h := eq_C_constantCoeff_of_forall_exists_pow_eq (p := p) (T₀ ⟨ω, hOmH₀ ω hω⟩) (fun N => by
      obtain ⟨d, hd⟩ := hroot (p ^ N) (pow_pos hp.pos N) ⟨ω, hω⟩
      refine ⟨T₀ ⟨d, hOmH₀ _ d.2⟩, ?_⟩
      rw [← map_pow]; congr 1; ext
      have := congrArg (fun c : Om => (c : H)) hd
      simpa using this)
    rw [h, hT₀.const]
  have hs : HasSubst (fun m => C lam⁻¹ * Ξ m) := hasSubst_C_inv_mul lam Ξ hΞ0
  have hφ₀Om : ∀ ω (hω : ω ∈ Om), φ₀ ⟨ω, hOmH₀ ω hω⟩ = C ω := by
    intro ω hω
    rw [hφ₀, substInvScaledComp_apply, hT₀Om ω hω, map_C, subst_C]; rfl
  have hφ₀x : ∀ m, φ₀ ⟨x m, hxH₀ m⟩ = C (x m) + Ξ m := by
    intro m
    have hxm : (⟨x m, hxH₀ m⟩ : H₀) = ⟨lam, hOmH₀ _ hlamO⟩ * ⟨x m / lam, hu m⟩ :=
      Subtype.ext (by simp [mul_div_cancel₀ _ hlam0])
    rw [hφ₀, substInvScaledComp_apply, hxm, map_mul, hT₀Om lam hlamO, hT₀.gen m, map_mul, map_C, map_add, map_C,
      map_X, subst_mul hs, subst_C, subst_add hs, subst_C, subst_X hs]
    show C lam * (C (x m / lam) + C lam⁻¹ * Ξ m) = C (x m) + Ξ m
    rw [mul_add, ← map_mul, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hlam0,
      mul_inv_cancel₀ hlam0, map_one, one_mul]
  set A : IntermediateField H₀ H := IntermediateField.adjoin H₀ (Set.range e) with hA
  have hAF : A ≤ F := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 heF)
  have hesep : ∀ m, IsSeparable H₀ (e m) := fun m => by
    have h := Algebra.IsSeparable.isSeparable H₀ (⟨e m, heF m⟩ : F)
    unfold IsSeparable at h ⊢
    rwa [← minpoly.algebraMap_eq (algebraMap F H).injective] at h
  have hAsep : Algebra.IsSeparable H₀ A :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable H₀ H).2 (by
      rintro _ ⟨m, rfl⟩; exact hesep m)
  have hAfin : FiniteDimensional H₀ A :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨m, rfl⟩; exact (hesep m).isIntegral)
  have hAH₁ : A.toSubfield = H₁ := by
    rw [hH₁, hA, IntermediateField.adjoin_toSubfield, Subfield.closure_union]
    congr 1
    rw [show Set.range (algebraMap H₀ H) = (H₀ : Set H) from Subtype.range_coe, Subfield.closure_eq]
  have hH₁c : IsClosed (H₁ : Set H) := by
    rw [← hAH₁]; exact isClosed_of_finiteDimensional H₀ hH₀c hK1 A
  refine ⟨hesep, hH₁c, ?_⟩
  obtain ⟨φ, hφK, hφc, hφcont⟩ := exists_continuous_ringHom_extension H₀ hH₀c hK1 A φ₀ hφ₀c hcont
  have hAc : IsClosed (A : Set H) := isClosed_of_finiteDimensional H₀ hH₀c hK1 A
  have hOmA : ∀ c ∈ Om, c ∈ A := fun c hc => by
    have : algebraMap H₀ H ⟨c, hOmH₀ c hc⟩ ∈ A := A.algebraMap_mem _
    exact this
  let eA : Fin j → A := fun m => ⟨e m, IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩⟩
  let xA : Fin j → A := fun m => algebraMap H₀ A ⟨x m, hxH₀ m⟩
  have hφx : ∀ m, φ (xA m) = C (x m) + Ξ m := fun m => by rw [hφK, hφ₀x]
  have hφOm : ∀ c (hc : c ∈ Om), φ ⟨c, hOmA c hc⟩ = C c := fun c hc => by
    have : (⟨c, hOmA c hc⟩ : A) = algebraMap H₀ A ⟨c, hOmH₀ c hc⟩ := rfl
    rw [this, hφK, hφ₀Om c hc]
  have hφU : ∀ m, C (x m) + Ξ m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => φ (eA i)) (U m) := by
    intro m
    let U' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j A := fun I => ⟨coeff I (U m), hOmA _ (hUO m I)⟩
    have hsH : HasSum (fun I : Fin j →₀ ℕ => coeff I (U m) * I.prod fun i k => e i ^ k) (x m) := by
      rw [← hUx m]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval he (ArtinSchreierTower.HasIntegralCoeffs.hasBoundedCoeffs (hUi m))).hasSum
    have hsA : HasSum (fun I : Fin j →₀ ℕ => coeff I U' * I.prod fun i k => eA i ^ k) (xA m) := by
      rw [← (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : A → H)).hasSum_iff
        (g := A.val)]
      convert hsH using 1
      · funext I
        simp [U', eA, Finsupp.prod]
        exact Or.inl rfl
      · rfl
    have h := map_evalTsum_eq_comp φ hφcont eA U' (U m) (fun I => hφOm _ (hUO m I)) hsA.summable
    rw [show Desingularization.NonarchimedeanAnalysis.evalTsum eA U' = xA m from hsA.tsum_eq, hφx] at h
    exact h
  set Z : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := fun i => φ (eA i) - C (e i) with hZ
  have hZ0 : ∀ i, constantCoeff (Z i) = 0 := fun i => by
    rw [hZ, map_sub, hφc, constantCoeff_C, sub_self]
  have hZΞ : ∀ m, subst Z (Ξ m) = Ξ m := by
    intro m
    have h := hφU m
    have h2 : (fun i => φ (eA i)) = fun i => C (e i) + Z i := funext fun i => by rw [hZ]; ring
    rw [h2, comp_add_C_eq_comp_translateSubst he (ArtinSchreierTower.HasIntegralCoeffs.hasBoundedCoeffs (hUi m)) hZ0] at h
    have h3 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m) = C (x m) + Ξ m := by rw [hΞ]; ring
    rw [h3, comp_C_add hZ0, add_right_inj] at h
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hZ0]; exact h.symm
  have hlinΞ : jacobianAtOrigin Ξ ≠ 0 := by
    have : Ξ = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst e) (U m) - C (x m) := rfl
    rw [this, jacobianAtOrigin_sub_C]; exact hlin
  obtain ⟨⟨s, hsN, -⟩, -⟩ := hN j H Ξ (fun m => ⟨hΞi m, hΞ0 m⟩) hlinΞ
  have hZX : ∀ i, Z i = X i := by
    intro i
    have hsZ := hasSubst_of_constantCoeff_zero hZ0
    have hsΞ := hasSubst_of_constantCoeff_zero hΞ0
    calc Z i = subst Z (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := (subst_X hsZ i).symm
      _ = subst Z (subst Ξ (s i)) := by rw [(hsN i).2.2]
      _ = subst (fun k => subst Z (Ξ k)) (s i) := subst_comp_subst_apply hsΞ hsZ _
      _ = subst Ξ (s i) := by simp_rw [hZΞ]
      _ = X i := (hsN i).2.2
  have hφe : ∀ i, φ (eA i) = C (e i) + X i := fun i => by
    rw [← hZX i, hZ]; ring
  have hmemA : ∀ c ∈ H₀, c ∈ A.toSubfield := fun c hc => A.algebraMap_mem ⟨c, hc⟩
  have heA : ∀ i, e i ∈ A.toSubfield := fun i => (eA i).2
  have hΞA : ∀ m, CoeffsMem A.toSubfield (Ξ m) := fun m =>
    coeffsMem_sub (coeffsMem_comp A.toSubfield hAc (coeffsMem_translateSubst heA) fun I => hmemA _ (hOmH₀ _ (hUO m I)))
      (coeffsMem_C (hmemA _ (hxH₀ m)))
  have hφ₀A : ∀ r : H₀, CoeffsMem A.toSubfield (φ₀ r) := fun r J => by
    rw [hφ₀, coeff_substInvScaledComp]
    refine sum_mem fun K _ => mul_mem (hmemA _ (coeff K (T₀ r)).2) ?_
    refine coeffsMem_monomialSubst (fun m => coeffsMem_mul (coeffsMem_C ?_) (hΞA m)) K J
    exact inv_mem (hmemA _ (hOmH₀ _ hlamO))
  have hadj : A.toSubalgebra = Algebra.adjoin H₀ (Set.range e) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by
      rintro _ ⟨m, rfl⟩; exact (hesep m).isIntegral.isAlgebraic)
  have hgood : ∀ ν' : ℝ, 0 < ν' → ν' ≤ l → ∀ z : A, CoeffsMem A.toSubfield (φ z) ∧ IsBoundedAtRadius ν' (φ z) := by
    intro ν' hν' hν'l z
    have hz : (z : H) ∈ Algebra.adjoin H₀ (Set.range e) := by rw [← hadj]; exact z.2
    have key : ∀ (w : H) (hw : w ∈ Algebra.adjoin H₀ (Set.range e)),
        CoeffsMem A.toSubfield (φ ⟨w, by rw [← hadj] at hw; exact hw⟩) ∧
          IsBoundedAtRadius ν' (φ ⟨w, by rw [← hadj] at hw; exact hw⟩) := by
      intro w hw
      induction hw using Algebra.adjoin_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        have : (⟨e i, _⟩ : A) = eA i := rfl
        rw [this, hφe]
        exact ⟨coeffsMem_add (coeffsMem_C (heA i)) (coeffsMem_X _ i), (isBoundedAtRadius_C ν' _).add (isBoundedAtRadius_X hν'.le i) hν'.le⟩
      | algebraMap r =>
        have : (⟨algebraMap H₀ H r, _⟩ : A) = algebraMap H₀ A r := rfl
        rw [this, hφK]
        exact ⟨hφ₀A r, ⟨‖r‖, fun I => hbound ν' hν' hν'l r I⟩⟩
      | add w w' hw hw' ih ih' =>
        have : (⟨w + w', _⟩ : A) = ⟨w, by rw [← hadj] at hw; exact hw⟩ +
          ⟨w', by rw [← hadj] at hw'; exact hw'⟩ := rfl
        rw [this, map_add]
        exact ⟨coeffsMem_add ih.1 ih'.1, ih.2.add ih'.2 hν'.le⟩
      | mul w w' hw hw' ih ih' =>
        have : (⟨w * w', _⟩ : A) = ⟨w, by rw [← hadj] at hw; exact hw⟩ *
          ⟨w', by rw [← hadj] at hw'; exact hw'⟩ := rfl
        rw [this, map_mul]
        exact ⟨coeffsMem_mul ih.1 ih'.1, ih.2.mul ih'.2 hν'⟩
    exact key z hz
  subst hAH₁
  intro ν b hν hνl y hy
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hl0 ((div_lt_one hl0).2 hνl)
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, pow_zero] at hn; linarith
    · exact h
  obtain ⟨d, hd⟩ := hroot n hn0 (⟨lam, hlamO⟩ ^ (n + 1))
  have hdn : ‖(d : H)‖ ^ n = l ^ (n + 1) := by
    have := congrArg (fun c : Om => ‖(c : H)‖) hd
    simpa [norm_pow, hlaml] using this
  set ν'' := ‖(d : H)‖ with hν''
  have hν''0 : 0 < ν'' := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h, zero_pow hn0.ne'] at hdn
    exact (pow_pos hl0 _).ne' hdn.symm
  have hν''l : ν'' < l := by
    have : ν'' ^ n < l ^ n := by
      rw [hdn, pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hl0 _) hl1
    exact lt_of_pow_lt_pow_left₀ n hl0.le this
  have hνν'' : ν ≤ ν'' := by
    have h1 : ν ^ n ≤ ν'' ^ n := by
      rw [hdn, pow_succ]
      have : ν ^ n = (ν / l) ^ n * l ^ n := by
        rw [div_pow, div_mul_cancel₀ _ (pow_pos hl0 _).ne']
      rw [this, mul_comm]
      exact mul_le_mul_of_nonneg_left hn.le (pow_nonneg hl0.le _)
    exact le_of_pow_le_pow_left₀ hn0.ne' hν''0.le h1
  have hNormCoeffMulPowLe := norm_coeff_mul_pow_le_norm_of_finiteDimensional H₀ hH₀c hK1 A φ d ν'' rfl hν''0
    (fun r I => by rw [hφK]; exact hbound ν'' hν''0 hν''l.le r I)
    (fun z => (hgood ν'' hν''0 hν''l.le z).2)
  let ι' : A.toSubfield →+* A :=
    { toFun := fun z => ⟨z.1, z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨ψ', hψ'⟩ := exists_ringHom_lift_of_coeffsMem A.toSubfield (φ.comp ι')
    (fun z => (hgood l hl0 le_rfl (ι' z)).1)
  have hcoe : ∀ z I, ((coeff I (ψ' z) : A.toSubfield) : H) = coeff I (φ (ι' z)) := fun z I => by
    have := congrArg (coeff I) (hψ' z); rw [coeff_map] at this; exact this
  have hAp : CharP A.toSubfield p := RingHom.charP A.toSubfield.subtype Subtype.val_injective p
  let f : Fin j → A.toSubfield := fun m => ⟨a m + e m, add_mem (hmemA _ (hOmH₀ _ (haO m))) (heA m)⟩
  let yv : Fin j → A.toSubfield := fun m => ⟨x m / lam, hmemA _ (hu m)⟩
  have hspan : ∀ w : A.toSubfield, ∃ c : (Fin j → Fin p) → A.toSubfield,
      w = ∑ I, evalMonomial yv I * c I ^ p := by
    intro w
    obtain ⟨c, hc⟩ := exists_sum_monomial_mul_pow_of_isSeparable H₀ A (fun m => (⟨x m / lam, hu m⟩ : H₀)) hopb.1 (ι' w)
    refine ⟨fun I => ⟨(c I : H), (c I).2⟩, Subtype.ext ?_⟩
    have := congrArg Subtype.val hc
    simp only [evalMonomial, yv]
    push_cast at this ⊢
    exact this
  have hconst : ∀ w : A.toSubfield, constantCoeff (ψ' w) = w := fun w => by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, hcoe, coeff_zero_eq_constantCoeff_apply, hφc]; rfl
  have hgen : ∀ m, ψ' (f m) = C (f m) + X m := by
    intro m
    apply map_subtype_injective A.toSubfield
    rw [hψ', RingHom.comp_apply]
    have : ι' (f m) = ⟨a m, hOmA _ (haO m)⟩ + eA m := rfl
    rw [this, map_add, hφOm _ (haO m), hφe, map_add, map_C, map_X]
    show _ = C (a m + e m) + X m
    rw [map_add]; ring
  have hbd : ∀ (w : A.toSubfield) (I : Fin j →₀ ℕ), ‖coeff I (ψ' w)‖ * ν ^ I.degree ≤ ‖w‖ := by
    intro w I
    have h1 : ‖coeff I (ψ' w)‖ = ‖coeff I (φ (ι' w))‖ := by
      rw [← hcoe]; rfl
    rw [h1]
    calc ‖coeff I (φ (ι' w))‖ * ν ^ I.degree ≤ ‖coeff I (φ (ι' w))‖ * ν'' ^ I.degree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hν.le hνν'' _) (norm_nonneg _)
      _ ≤ ‖((ι' w : A) : H)‖ := hNormCoeffMulPowLe (ι' w) I
      _ = ‖w‖ := rfl
  have hres := hPB A.toSubfield j b f yv ψ' ν hν (hνl.trans hl1).le (fun m => hfa m) hspan hconst
    hgen hbd ⟨y, hy⟩
  refine (existsUnique_congr fun c => ?_).1 hres
  refine and_congr ?_ Iff.rfl
  rw [Subtype.ext_iff]
  push_cast
  rfl
end

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries
