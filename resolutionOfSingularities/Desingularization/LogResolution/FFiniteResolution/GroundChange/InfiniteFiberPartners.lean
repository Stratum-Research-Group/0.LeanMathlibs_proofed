import Desingularization.LogResolution.FFiniteResolution.GroundChange.FiniteFiberOfSeparated
import Desingularization.LogResolution.FFiniteResolution.GroundChange.TaylorSeriesResidues
import Desingularization.LogResolution.FFiniteResolution.GroundChange.IsometricAutomorphismMoving
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.ZeroLocusDimension
import Desingularization.LogResolution.IsometricExtensions.AgreeWithinDistance
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
import Desingularization.LogResolution.IsometricExtensions.UltrametricInverseFunction
import Desingularization.LogResolution.IsometricExtensions.BigIsometricExtension
import Desingularization.LogResolution.IsometricExtensions.UniversalIsometricExtension
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.LogResolution.UniformizationStates.GaussFieldExistence
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.CompleteValuedFields.EvalTsum
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
import Desingularization.CompleteValuedFields.GaussField
import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnected
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs
import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.LogResolution.IsometricExtensions.RealHahnSeriesField
import Desingularization.LogResolution.IsometricExtensions.NormResidue
import Desingularization.CompleteValuedFields.AmalgamationDefs
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.NonstandardHull
import Desingularization.LogResolution.UniformizationStates.MaximalImmediateExtension
import Desingularization.HahnEmbedding.ResidueAutomorphism
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesSubring
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.Evaluation
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.WeierstrassDivision
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.LinearChangeOfVariables
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.KrullDimension
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.MaximalIdeals
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.EvaluationKernels
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.MonicEquations
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.CoefficientBounds
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField
import Desingularization.LogResolution.UniformizationStates.FiberPoints
import Desingularization.LogResolution.UniformizationStates.ImmediateConnectedness
import Desingularization.LogResolution.UniformizationStates.RelativeAlgebraicClosure
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.UniformizationStates.ClosureAlgebraicClosure
import Desingularization.LogResolution.IsometricExtensions.TaylorRingHomConstruction
import Desingularization.LogResolution.IsometricExtensions.DisplacedTaylorRingHom
import Desingularization.LogResolution.IsometricExtensions.NewtonIterate
import Desingularization.LogResolution.IsometricExtensions.FormalInverseLowDegree
import Desingularization.CompleteValuedFields.BoundedSeriesFractionField
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.TaylorAtGaussPoint

theorem ringHom_eq_of_eq_on_pBasis {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {t : ι → K} (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) {R : Type u} [NormedField R] [IsUltrametricDist R] [CharP R p]
    (f g : K →+* R) (hft : ∀ i, f (t i) = g (t i)) (hb : ∀ i, ‖f (t i)‖ ≤ 1) {r : ℝ} (hr1 : r < 1)
    (hfg : ∀ c, ‖f c - g c‖ ≤ r) : f = g := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hfg 0)
  have hmon : ∀ I : ι → Fin p, ‖f (∏ i, t i ^ (I i : ℕ))‖ ≤ 1 := fun I => by
    rw [map_prod, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb i)
  have hmon' : ∀ I : ι → Fin p, f (∏ i, t i ^ (I i : ℕ)) = g (∏ i, t i ^ (I i : ℕ)) := fun I => by
    simp only [map_prod, map_pow, hft]
  have key : ∀ n : ℕ, ∀ c, ‖f c - g c‖ ≤ r ^ (p ^ n) := by
    intro n
    induction n with
    | zero => intro c; simpa using hfg c
    | succ n ih =>
      intro c
      obtain ⟨a, ha, -⟩ := hpb c
      rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr0 _) fun I _ => ?_
      rw [map_mul, map_mul, hmon' I, ← mul_sub, map_pow, map_pow, ← sub_pow_char, norm_mul, norm_pow]
      rw [← hmon' I]
      calc ‖f (∏ i, t i ^ (I i : ℕ))‖ * ‖f (a I) - g (a I)‖ ^ p ≤ 1 * (r ^ p ^ n) ^ p :=
            mul_le_mul (hmon I) (pow_le_pow_left₀ (norm_nonneg _) (ih _) _) (by positivity) zero_le_one
        _ = r ^ p ^ (n + 1) := by rw [one_mul, ← pow_mul, pow_succ]
  ext c
  rw [← sub_eq_zero, ← norm_eq_zero]
  by_contra hne
  have hpos : 0 < ‖f c - g c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hr1
  have h1 : r ^ p ^ n ≤ r ^ n :=
    pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_pow_self hp.out.one_lt).le
  linarith [key n c]

noncomputable def taylorAt {K : Type u} [Field K] {n : ℕ} (tk : K →+* MvPowerSeries (Fin n) K) {R : Type u}
    [NormedField R] [IsUltrametricDist R] [CompleteSpace R] (f : K →+* R) (hf : ∀ c, ‖f c‖ ≤ 1)
    (z : Fin n → R) (hz : ∀ b, ‖z b‖ < 1) : K →+* R where
  toFun c := Desingularization.NonarchimedeanAnalysis.evalTsum z (map f (tk c))
  map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one z
  map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero z
  map_mul' a b := by
    simp only [map_mul]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz ⟨1, fun I => by rw [coeff_map]; exact hf _⟩ ⟨1, fun I => by rw [coeff_map]; exact hf _⟩
  map_add' a b := by
    simp only [map_add]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz ⟨1, fun I => by rw [coeff_map]; exact hf _⟩ ⟨1, fun I => by rw [coeff_map]; exact hf _⟩

theorem taylorAt_apply {K : Type u} [Field K] {n : ℕ} (tk : K →+* MvPowerSeries (Fin n) K) {R : Type u}
    [NormedField R] [IsUltrametricDist R] [CompleteSpace R] (f : K →+* R) (hf : ∀ c, ‖f c‖ ≤ 1)
    (z : Fin n → R) (hz : ∀ b, ‖z b‖ < 1) (c : K) : taylorAt tk f hf z hz c = Desingularization.NonarchimedeanAnalysis.evalTsum z (map f (tk c)) := rfl

theorem norm_taylorAt_sub_le {K : Type u} [Field K] {n : ℕ} (tk : K →+* MvPowerSeries (Fin n) K)
    (htk : ∀ c, constantCoeff (tk c) = c) {R : Type u}
    [NormedField R] [IsUltrametricDist R] [CompleteSpace R] (f : K →+* R) (hf : ∀ c, ‖f c‖ ≤ 1)
    (z : Fin n → R) (hz : ∀ b, ‖z b‖ < 1) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hzζ : ∀ b, ‖z b‖ ≤ ζ) (c : K) :
    ‖taylorAt tk f hf z hz c - f c‖ ≤ ζ := by
  classical
  have hB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map f (tk c)) := ⟨1, fun I => by rw [coeff_map]; exact hf _⟩
  have e : taylorAt tk f hf z hz c - f c = Desingularization.NonarchimedeanAnalysis.evalTsum z (map f (tk c) - C (f c)) := by
    rw [taylorAt_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz hB (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hζ0 fun I => ?_
  by_cases hI : I = 0
  · subst hI
    simp [coeff_zero_eq_constantCoeff, htk]
    exact hζ0
  · rw [map_sub, coeff_C, if_neg hI, sub_zero, coeff_map, norm_mul]
    have hdeg : 1 ≤ I.degree := by
      rcases Nat.eq_zero_or_pos I.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff I).1 h) hI
      · exact h
    calc ‖f (coeff I (tk c))‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I‖ ≤ 1 * ζ ^ I.degree :=
          mul_le_mul (hf _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hζ0 hzζ I) (norm_nonneg _) zero_le_one
      _ ≤ ζ := by rw [one_mul]; exact (pow_le_pow_of_le_one hζ0 hζ1 hdeg).trans (by rw [pow_one])

theorem exists_taylorHom_of_isPBasis {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p] {e0 e'' : ℕ} (s0 : Fin e0 → K)
    (ss : Fin e'' → K) (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)) :
    ∃ tk : K →+* MvPowerSeries (Fin e'') K, (∀ c, constantCoeff (tk c) = c) ∧
      (∀ b, tk (ss b) = C (ss b) + X b) ∧ ∀ i, tk (s0 i) = C (s0 i) := by
  obtain ⟨T, ⟨hT1, hT2⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p K (Sum.elim s0 ss) hpb
  let a : Fin e0 ⊕ Fin e'' → MvPowerSeries (Fin e'') K := Sum.elim 0 X
  have ha0 : ∀ s, constantCoeff (a s) = 0 := by rintro (i | b) <;> simp [a]
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  let sub : MvPowerSeries (Fin e0 ⊕ Fin e'') K →+* MvPowerSeries (Fin e'') K := (MvPowerSeries.substAlgHom (R := K) ha).toRingHom
  have hsub : ∀ f, sub f = subst a f := fun f => MvPowerSeries.substAlgHom_apply ha f
  have hsubC : ∀ c : K, sub (C c) = C c := fun c => by rw [hsub, subst_C]
  refine ⟨sub.comp T, fun c => ?_, fun b => ?_, fun i => ?_⟩
  · have e : T c = C (constantCoeff (T c)) + (T c - C (constantCoeff (T c))) := by ring
    rw [RingHom.comp_apply, e, map_add, map_add, hsubC, constantCoeff_C, hsub,
      constantCoeff_subst_eq_zero ha ha0 (by simp), add_zero, hT2]
  · have h := hT1 (Sum.inr b)
    rw [RingHom.comp_apply, show ss b = Sum.elim s0 ss (Sum.inr b) from rfl, h, map_add, hsub, hsub, subst_X ha]
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, ← hsub, hsubC]
    rfl
  · have h := hT1 (Sum.inl i)
    rw [RingHom.comp_apply, show s0 i = Sum.elim s0 ss (Sum.inl i) from rfl, h, map_add, hsub, hsub, subst_X ha]
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, ← hsub, hsubC]
    simp [a]

section
variable {p : ℕ}

theorem norm_monomial_le {Q : Type u} [NormedField Q] {n : ℕ} {w : Fin n → Q} {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ b, ‖w b‖ ≤ r) (m : Fin n →₀ ℕ) : ‖m.prod fun i e => w i ^ e‖ ≤ r ^ m.degree := by
  classical
  have hd : m.degree = ∑ i ∈ m.support, m i := rfl
  rw [Finsupp.prod, norm_prod, hd, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw i) _

theorem norm_eval₂_le_of_coeff {K Q : Type u} [Field K] [NormedField Q] [IsUltrametricDist Q] {n : ℕ} (T : K →+* Q)
    {w : Fin n → Q} {r : ℝ} (hr : 0 ≤ r) (hw : ∀ b, ‖w b‖ ≤ r) (F : MvPolynomial (Fin n) K) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ m, ‖T (F.coeff m)‖ * r ^ m.degree ≤ c) : ‖MvPolynomial.eval₂ T w F‖ ≤ c := by
  rw [MvPolynomial.eval₂_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun m _ => ?_
  rw [norm_mul]
  refine le_trans ?_ (h m)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := norm_monomial_le hr hw m
  rwa [Finsupp.prod_fintype _ _ (fun i => pow_zero _)] at this

theorem exists_isometry_gaussField_ext {j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}
    {A : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GenericAnchor (p := p) G β} {Kh : Subfield G.E} (D : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GaussExtension A Kh) {Q : Type u}
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (T : G.E →+* Q) (hT : ∀ x, ‖T x‖ = ‖x‖)
    (w : Fin A.e'' → Q) (hw : ∀ b, ‖w b‖ ≤ D.ρ')
    (hg : ∀ (F : MvPolynomial (Fin A.e'') G.E) I, ‖F.coeff I‖ * D.ρ' ^ I.degree ≤ ‖MvPolynomial.eval₂ T w F‖) :
    ∃ Tp : D.KbP →+* Q, (∀ x, ‖Tp x‖ = ‖x‖) ∧ (∀ x, Tp (D.emb x) = T x) ∧ ∀ b, Tp (D.Y b) = w b := by
  classical
  let R := MvPolynomial (Fin A.e'') G.E
  have hρ0 := D.ρ'_pos
  have hn : ∀ F : R, ‖MvPolynomial.eval₂ T w F‖ = ‖MvPolynomial.eval₂ D.emb D.Y F‖ := fun F =>
    le_antisymm
      (norm_eval₂_le_of_coeff T hρ0.le hw F (norm_nonneg _) fun m => by rw [hT]; exact D.gauss_ge F m)
      (D.gauss_le F _ fun m => hg F m)
  have inj : ∀ {S : Type u} [NormedField S] (f : G.E →+* S) (y : Fin A.e'' → S),
      (∀ (F : R) I, ‖F.coeff I‖ * D.ρ' ^ I.degree ≤ ‖MvPolynomial.eval₂ f y F‖) →
      Function.Injective (MvPolynomial.eval₂Hom f y) := by
    intro S _ f y h
    rw [injective_iff_map_eq_zero]
    intro F hF
    ext m
    have h1 := h F m
    rw [show MvPolynomial.eval₂ f y F = 0 from hF, norm_zero] at h1
    have h3 : ‖F.coeff m‖ ≤ 0 := by
      by_contra hne
      push Not at hne
      have := mul_pos hne (pow_pos hρ0 m.degree)
      linarith
    simpa using le_antisymm h3 (norm_nonneg _)
  have hiα := inj D.emb D.Y D.gauss_ge
  have hiβ := inj T w hg
  let α : FractionRing R →+* D.KbP := IsFractionRing.lift hiα
  let β' : FractionRing R →+* Q := IsFractionRing.lift hiβ
  have hα : ∀ F, α (algebraMap R _ F) = MvPolynomial.eval₂ D.emb D.Y F := IsFractionRing.lift_algebraMap hiα
  have hβ : ∀ F, β' (algebraMap R _ F) = MvPolynomial.eval₂ T w F := IsFractionRing.lift_algebraMap hiβ
  have hαβ : ∀ z, ‖β' z‖ = ‖α z‖ := fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    rw [map_div₀, map_div₀, hα, hα, hβ, hβ, norm_div, norm_div, hn, hn]
  let e : FractionRing R ≃+* α.fieldRange :=
    RingEquiv.ofBijective α.rangeRestrictField α.rangeRestrictField_bijective
  let σ : α.fieldRange →+* Q := β'.comp e.symm.toRingHom
  have hσ : ∀ z, σ (e z) = β' z := fun z => congrArg β' (e.symm_apply_apply z)
  have hσn : ∀ x, ‖σ x‖ = ‖(x : D.KbP)‖ := fun x => by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hσ, hαβ]
    rfl
  have hu : UniformContinuous σ := (AddMonoidHomClass.isometry_of_norm σ hσn).uniformContinuous
  have hi : IsUniformInducing α.fieldRange.subtype := isUniformEmbedding_subtype_val.isUniformInducing
  have hd : DenseRange α.fieldRange.subtype := by
    rw [Metric.denseRange_iff]
    intro x r hr
    obtain ⟨a, b, hab⟩ := D.dense x r hr
    refine ⟨e (algebraMap R _ a / algebraMap R _ b), ?_⟩
    have he : α.fieldRange.subtype (e (algebraMap R _ a / algebraMap R _ b)) =
        MvPolynomial.eval₂ D.emb D.Y a / MvPolynomial.eval₂ D.emb D.Y b := by
      show α (algebraMap R _ a / algebraMap R _ b) = _
      rw [map_div₀, hα, hα]
    rw [he, dist_eq_norm]
    exact hab
  let J : D.KbP →+* Q := IsDenseInducing.extendRingHom hi hd hu
  have hJ : ∀ x : α.fieldRange, J x = σ x := fun x =>
    (hi.isDenseInducing hd).extend_eq hu.continuous x
  have hc : Continuous J := (uniformContinuous_uniformly_extend hi hd hu).continuous
  have hp : ∀ F : R, J (MvPolynomial.eval₂ D.emb D.Y F) = MvPolynomial.eval₂ T w F := fun F => by
    have := hJ (e (algebraMap R _ F))
    rw [hσ, hβ] at this
    rw [← this]
    congr 1
    show _ = α (algebraMap R _ F)
    rw [hα]
  refine ⟨J, fun x => ?_, fun x => by simpa using hp (MvPolynomial.C x),
    fun b => by simpa using hp (MvPolynomial.X b)⟩
  refine hd.induction_on (p := fun x => ‖J x‖ = ‖x‖) x
    (isClosed_eq hc.norm continuous_norm) fun y => ?_
  exact (congrArg norm (hJ y)).trans (hσn y)

end

theorem exists_gaussPoint_radius_one (p : ℕ) [hp : Fact p.Prime] (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p]
    (n : ℕ) : ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : CompleteSpace Q) (ι : N →+* Q)
      (w : Fin n → Q), (∀ x, ‖ι x‖ = ‖x‖) ∧ (∀ b, ‖w b‖ ≤ 1) ∧
      ∀ (F : MvPolynomial (Fin n) N) I, ‖F.coeff I‖ ≤ ‖MvPolynomial.eval₂ ι w F‖ := by
  classical
  let k' := ULift.{u} (ZMod p)
  let _ : Algebra k' N := ((ZMod.castHom (dvd_refl p) N).comp (ULift.ringEquiv.toRingHom)).toAlgebra
  have htriv : ∀ c : k', c ≠ 0 → ‖algebraMap k' N c‖ = 1 := by
    intro c hc
    have hx : algebraMap k' N c ≠ 0 := (map_ne_zero _).2 hc
    have hc' : ULift.down c ≠ 0 := fun h => hc (by ext; simpa using h)
    have h1 : algebraMap k' N c ^ (p - 1) = 1 := by
      rw [← map_pow]
      have : c ^ (p - 1) = 1 := by
        ext
        rw [ULift.pow_down, ULift.one_down]
        exact ZMod.pow_card_sub_one_eq_one hc'
      rw [this, map_one]
    have h2 : ‖algebraMap k' N c‖ ^ (p - 1) = 1 := by rw [← norm_pow, h1, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := hp.out.two_le; omega)).1 h2
  obtain ⟨Ω, _, _, _, i, hbig, hi, -⟩ := Desingularization.LogResolution.FiberSystems.existsBigIsometricExtension_of_smallExtensionEmbeds (k := k') (Desingularization.LogResolution.FiberSystems.smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed existsIsometricCompleteAlgClosed) N htriv 0
  obtain ⟨G1⟩ := gaussFieldExists_of_perfectBaseField (k := k') (p := p) n Ω hbig
  refine ⟨G1.E, inferInstance, inferInstance, inferInstance,
    G1.ψ.comp ((algebraMap Ω G1.O).comp (i : N →+* Ω)), fun b => G1.ψ (G1.u b), fun x => ?_, fun b => ?_,
    fun F I => ?_⟩
  · simp only [RingHom.coe_comp, Function.comp_apply]
    rw [G1.iso, show (((algebraMap Ω G1.O) ((i : N →+* Ω) x) : G1.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Ω) = C (i x) from rfl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
    exact hi x
  · rw [G1.iso, G1.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X]
  · have hcoe : ∀ φ : MvPolynomial (Fin n) N, ((MvPolynomial.eval₂ ((algebraMap Ω G1.O).comp (i : N →+* Ω))
        G1.u φ : G1.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Ω) = ((MvPolynomial.map (i : N →+* Ω) φ : MvPolynomial (Fin n) Ω) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Ω) := by
      intro φ
      have e := MvPolynomial.eval₂_comp_left (G1.O.val : G1.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Ω) ((algebraMap Ω G1.O).comp (i : N →+* Ω)) G1.u φ
      change (G1.O.val : G1.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Ω) _ = _
      rw [e]
      have : (MvPolynomial.eval₂Hom ((G1.O.val : G1.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Ω).comp ((algebraMap Ω G1.O).comp (i : N →+* Ω)))
          (G1.O.val ∘ G1.u)) = (MvPolynomial.coeToMvPowerSeries.ringHom).comp
            (MvPolynomial.map (i : N →+* Ω)) := by
        refine MvPolynomial.ringHom_ext (fun r => ?_) (fun b => ?_)
        · simp [MvPolynomial.coeToMvPowerSeries.ringHom]
          exact (MvPolynomial.coe_C _).symm
        · simp [MvPolynomial.coeToMvPowerSeries.ringHom, G1.u_eq]
          exact (MvPolynomial.coe_X _).symm
      exact congrArg (fun f => f φ) this
    have e1 : MvPolynomial.eval₂ (G1.ψ.comp ((algebraMap Ω G1.O).comp (i : N →+* Ω))) (fun b => G1.ψ (G1.u b)) F =
        G1.ψ (MvPolynomial.eval₂ ((algebraMap Ω G1.O).comp (i : N →+* Ω)) G1.u F) :=
      (MvPolynomial.eval₂_comp_left G1.ψ _ G1.u F).symm
    rw [e1, G1.iso, hcoe]
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((MvPolynomial.map (i : N →+* Ω) F : MvPolynomial (Fin n) Ω) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Ω) := by
      rw [← hcoe]; exact (G1.O_eq _).1 (Subtype.prop _)
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb I
    rwa [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, show (i : N →+* Ω) (F.coeff I) = i (F.coeff I) from rfl,
      hi] at this

theorem norm_coeff_mul_pow_degree_le_eval₂_smul {N Q : Type u} [Field N] [NormedField Q] {n : ℕ} (ι : N →+* Q) (w : Fin n → Q)
    (h0 : ∀ (F : MvPolynomial (Fin n) N) I, ‖ι (F.coeff I)‖ ≤ ‖MvPolynomial.eval₂ ι w F‖) (c : N)
    (F : MvPolynomial (Fin n) N) (I : Fin n →₀ ℕ) :
    ‖ι (F.coeff I)‖ * ‖ι c‖ ^ I.degree ≤ ‖MvPolynomial.eval₂ ι (fun b => ι c * w b) F‖ := by
  classical
  let F' : MvPolynomial (Fin n) N := ∑ J ∈ F.support, MvPolynomial.monomial J (F.coeff J * c ^ J.degree)
  have hc : F'.coeff I = F.coeff I * c ^ I.degree := by
    simp only [F', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 h, zero_mul]
  have he : MvPolynomial.eval₂ ι (fun b => ι c * w b) F = MvPolynomial.eval₂ ι w F' := by
    rw [MvPolynomial.eval₂_eq', show MvPolynomial.eval₂ ι w F' = MvPolynomial.eval₂Hom ι w F' from rfl]
    simp only [F', map_sum, MvPolynomial.eval₂Hom_monomial]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul, map_pow, Finsupp.degree_eq_sum]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  rw [he]
  refine le_trans (le_of_eq ?_) (h0 F' I)
  rw [hc, map_mul, map_pow, norm_mul, norm_pow]

section
open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

theorem exists_pos_le_norm_sub_of_finite {X : Type*} [NormedAddCommGroup X] (s : Set X) (hs : s.Finite) (w : X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ s, v ≠ w → δ ≤ ‖v - w‖ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun v hv => absurd hv (Set.notMem_empty v)⟩
  | @insert a s _ _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases ha : a = w
    · refine ⟨δ, hδ, fun v hv hvw => ?_⟩
      rcases hv with rfl | hv
      · exact absurd ha hvw
      · exact h v hv hvw
    · have hpos : 0 < ‖a - w‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
      refine ⟨min δ ‖a - w‖, lt_min hδ hpos, fun v hv hvw => ?_⟩
      rcases hv with rfl | hv
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h v hv hvw)

section
variable {Om : Type u} [NontriviallyNormedField Om] [IsUltrametricDist Om] [CompleteSpace Om] [IsAlgClosed Om]

theorem exists_infinite_centers_near_of_finite_solutions (F₀ : Subfield Om) (hF₀ : ∀ x ∈ F₀, x ≠ 0 → ‖x‖ = 1) {n L : ℕ}
    (Fs : Fin L → MvPowerSeries (Fin n) Om) (hFs : ∀ l μ, coeff μ (Fs l) ∈ F₀)
    (a : Fin n → Fin L → Om) (y : Fin n → Om) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {ι : Type*} (S : Set ι)
    (hSi : S.Infinite) (z : ι → Fin n → Om) (hz : ∀ T ∈ S, ∀ b, ‖z T b‖ < 1)
    (hZ : ∀ T ∈ S, {w : Fin n → Om | (∀ b, ‖w b - z T b‖ ≤ r) ∧ ∀ i, ∑ l, a i l * eval (Fs l) w = y i}.Finite ∧
      {w : Fin n → Om | (∀ b, ‖w b - z T b‖ ≤ r) ∧ ∀ i, ∑ l, a i l * eval (Fs l) w = y i}.Nonempty) :
    ∃ w : Fin n → Om, {T ∈ S | ∀ b, ‖w b - z T b‖ ≤ r}.Infinite := by
  classical
  obtain ⟨F₁, hF01, hF₁⟩ := triviallyValuedLeCoefficientField (Ω := Om) F₀ hF₀
  obtain ⟨hS, hB, -, -, -, h1, -⟩ := substSeriesZeroLocusHasDim_of_isCoefficientField hF₁
  have hEv : EvalSummableRingHom F₁ := hB.2.2.1
  have hSS := hS n
  have hC : ∀ c : Om, MemSubstSeries F₁ (C c : MvPowerSeries (Fin n) Om) := fun c =>
    ⟨c, 1, hSS.1.1, by
      ext μ
      simp only [coeff_C, MvPowerSeries.coeff_smul, coeff_one, smul_eq_mul]
      split_ifs <;> simp⟩
  let H : Fin L → MvPowerSeries (Fin n) F₁ := fun l μ => ⟨coeff μ (Fs l), hF01 (hFs l μ)⟩
  have hH : ∀ l, mapCoeffField F₁ (H l) = Fs l := fun l => by
    ext μ
    rw [mapCoeffField, MvPowerSeries.coeff_map]
    rfl
  have hF : ∀ l, MemSubstSeries F₁ (Fs l) := fun l => by
    obtain ⟨k, yy, G, hy, hG⟩ := (containsConstantsAndVariables_of_isCoefficientField hF₁ n).2.1 (H l)
    exact ⟨1, Fs l, by rw [← hH l]; exact ⟨k, yy, G, hy, hG⟩, by simp⟩
  have hsum : ∀ (s : Finset (Fin L)) (g : Fin L → MvPowerSeries (Fin n) Om), (∀ l, MemSubstSeries F₁ (g l)) →
      MemSubstSeries F₁ (∑ l ∈ s, g l) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simpa using hSS.2.2.1
    | insert l s hl ih => rw [Finset.sum_insert hl]; exact (hSS.2.2.2.1 _ _ (hg l) ih).1
  let Ps : Fin n → MvPowerSeries (Fin n) Om := fun i => ∑ l, C (a i l) * Fs l - C (y i)
  have hPs : ∀ i, MemSubstSeries F₁ (Ps i) := fun i => by
    have h1' : MemSubstSeries F₁ (∑ l, C (a i l) * Fs l) := hsum _ _ fun l => (hSS.2.2.2.1 _ _ (hC _) (hF l)).2
    have h2' : MemSubstSeries F₁ (-C (y i)) := hSS.2.2.2.2 _ (hC _)
    have := (hSS.2.2.2.1 _ _ h1' h2').1
    simpa [Ps, sub_eq_add_neg] using this
  let I : Ideal (substSeries F₁ hS n) := Ideal.span (Set.range fun i => (⟨Ps i, hPs i⟩ : substSeries F₁ hS n))
  have hevPs : ∀ w ∈ OpenUnitPolydisc n, ∀ i, eval (Ps i) w = ∑ l, a i l * eval (Fs l) w - y i := by
    intro w hw i
    obtain ⟨-, -, hring, hCev, -⟩ := hEv n w hw
    have hs : ∀ (s : Finset (Fin L)), eval (∑ l ∈ s, C (a i l) * Fs l) w = ∑ l ∈ s, a i l * eval (Fs l) w := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        simpa using hCev 0
      | insert l s hl ih =>
        rw [Finset.sum_insert hl, Finset.sum_insert hl,
          (hring _ _ (hSS.2.2.2.1 _ _ (hC _) (hF l)).2
            (hsum s (fun l => C (a i l) * Fs l) fun l => (hSS.2.2.2.1 _ _ (hC _) (hF l)).2)).1,
          (hring _ _ (hC _) (hF l)).2, hCev, ih]
    have hneg : eval (-C (y i) : MvPowerSeries (Fin n) Om) w = -y i := by
      rw [← map_neg, hCev]
    have := (hring _ _ (hsum Finset.univ (fun l => C (a i l) * Fs l) fun l => (hSS.2.2.2.1 _ _ (hC _) (hF l)).2)
      (hSS.2.2.2.2 _ (hC (y i)))).1
    simp only [Ps, sub_eq_add_neg]
    rw [this, hs, hneg]
  have hzero : ∀ w ∈ OpenUnitPolydisc n, (∀ i, eval (Ps i) w = 0) → w ∈ zeroLocus (Subtype.val '' (I : Set (substSeries F₁ hS n))) := by
    intro w hw h0
    obtain ⟨-, -, hring, hCev, -⟩ := hEv n w hw
    refine ⟨hw, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h0 i
    | zero =>
      show eval (0 : MvPowerSeries (Fin n) Om) w = 0
      simpa using hCev 0
    | add x y _ _ hx hy =>
      show eval ((x : MvPowerSeries (Fin n) Om) + (y : MvPowerSeries (Fin n) Om)) w = 0
      rw [(hring _ _ x.2 y.2).1, hx, hy, add_zero]
    | smul c x _ hx =>
      show eval ((c : MvPowerSeries (Fin n) Om) * (x : MvPowerSeries (Fin n) Om)) w = 0
      rw [(hring _ _ c.2 x.2).2, hx, mul_zero]
  have hzero' : ∀ w, w ∈ zeroLocus (Subtype.val '' (I : Set (substSeries F₁ hS n))) → ∀ i, eval (Ps i) w = 0 := by
    intro w hw i
    exact hw.2 _ ⟨_, Ideal.subset_span ⟨i, rfl⟩, rfl⟩
  have hpick : ∀ T ∈ S, ∃ w, IsIsolatedZero (Subtype.val '' (I : Set (substSeries F₁ hS n))) w ∧
      ∀ b, ‖w b - z T b‖ ≤ r := by
    intro T hT
    obtain ⟨hfin, w, hwZ⟩ := hZ T hT
    have hwD : w ∈ OpenUnitPolydisc n := fun b => by
      have e : w b = (w b - z T b) + z T b := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hwZ.1 b |>.trans_lt hr1) (hz T hT b))
    obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_norm_sub_of_finite _ hfin w
    refine ⟨w, ⟨hzero w hwD fun i => by rw [hevPs w hwD, hwZ.2 i, sub_self], min δ r, lt_min hδ hr0,
      fun z' hz' hclose => ?_⟩, hwZ.1⟩
    have hz'Z : z' ∈ {w : Fin n → Om | (∀ b, ‖w b - z T b‖ ≤ r) ∧ ∀ i, ∑ l, a i l * eval (Fs l) w = y i} := by
      refine ⟨fun b => ?_, fun i => ?_⟩
      · have e : z' b - z T b = (z' b - w b) + (w b - z T b) := by ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le ((hclose b).le.trans (min_le_right _ _)) (hwZ.1 b))
      · have := hzero' z' hz' i
        rw [hevPs z' hz'.1] at this
        exact sub_eq_zero.1 this
    by_contra hne
    have h1' := hsep z' hz'Z hne
    have h2' : ‖z' - w‖ < min δ r := (pi_norm_lt_iff (lt_min hδ hr0)).2 fun b => by
      simpa using hclose b
    linarith [min_le_left δ r]
  choose! pk hpk using hpick
  have hfinZ := h1 n I
  by_contra hno
  push Not at hno
  have hcover : S ⊆ ⋃ w ∈ {z | IsIsolatedZero (Subtype.val '' (I : Set (substSeries F₁ hS n))) z},
      {T ∈ S | ∀ b, ‖w b - z T b‖ ≤ r} := by
    intro T hT
    exact Set.mem_biUnion (hpk T hT).1 ⟨hT, (hpk T hT).2⟩
  exact hSi ((hfinZ.biUnion fun w _ => hno w).subset hcover)

end

end

theorem eval_eq_evalTsum {Om : Type u} [NontriviallyNormedField Om] {n : ℕ} (f : MvPowerSeries (Fin n) Om) (w : Fin n → Om) :
    Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.eval f w = Desingularization.NonarchimedeanAnalysis.evalTsum w f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine tsum_congr fun I => ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

theorem eval₂_eval₂_X_add_C {N Q : Type u} [Field N] [CommRing Q] {n : ℕ} (ι : N →+* Q) (v : Fin n → Q) (δ : Fin n → N)
    (F : MvPolynomial (Fin n) N) :
    MvPolynomial.eval₂ ι v (MvPolynomial.eval₂ MvPolynomial.C (fun b => MvPolynomial.X b + MvPolynomial.C (δ b)) F) =
      MvPolynomial.eval₂ ι (fun b => v b + ι (δ b)) F := by
  have : (MvPolynomial.eval₂Hom ι v).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun b => MvPolynomial.X b + MvPolynomial.C (δ b))) =
      MvPolynomial.eval₂Hom ι (fun b => v b + ι (δ b)) :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun b => by simp)
  exact congrArg (fun g => g F) this

theorem norm_coeff_mul_pow_degree_le_eval₂_add {N Q : Type u} [Field N] [NormedField Q] [IsUltrametricDist Q] {n : ℕ} (ι : N →+* Q)
    {r : ℝ} (hr : 0 ≤ r) (v : Fin n → Q) (hv : ∀ b, ‖v b‖ ≤ r)
    (hg : ∀ (F : MvPolynomial (Fin n) N) I, ‖ι (F.coeff I)‖ * r ^ I.degree ≤ ‖MvPolynomial.eval₂ ι v F‖)
    (δ : Fin n → N) (hδ : ∀ b, ‖ι (δ b)‖ ≤ r) (F : MvPolynomial (Fin n) N) (I : Fin n →₀ ℕ) :
    ‖ι (F.coeff I)‖ * r ^ I.degree ≤ ‖MvPolynomial.eval₂ ι (fun b => v b + ι (δ b)) F‖ := by
  set G := MvPolynomial.eval₂ MvPolynomial.C (fun b => MvPolynomial.X b + MvPolynomial.C (δ b)) F
  have e1 : MvPolynomial.eval₂ ι (fun b => v b + ι (δ b)) F = MvPolynomial.eval₂ ι v G := (eval₂_eval₂_X_add_C ι v δ F).symm
  have e2 : MvPolynomial.eval₂ ι v F = MvPolynomial.eval₂ ι (fun b => v b - ι (δ b)) G := by
    rw [eval₂_eval₂_X_add_C]; simp
  have hv' : ∀ b, ‖v b - ι (δ b)‖ ≤ r := fun b => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv b) (by rw [norm_neg]; exact hδ b))
  rw [e1]
  refine (hg F I).trans ?_
  rw [e2]
  exact norm_eval₂_le_of_coeff ι hr hv' G (norm_nonneg _) fun m => hg G m

theorem agreeWithinDistance_comp {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O} {H H' : Type u}
    [NormedField H] [NormedField H'] (ι : H →+* H') (hι : ∀ x, ‖ι x‖ = ‖x‖) {d : ℝ} {T₁ T₂ : G.E →+* H}
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂) : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d (ι.comp T₁) (ι.comp T₂) := by
  obtain ⟨⟨hn, hP, hβ⟩, hd⟩ := h
  refine ⟨⟨fun x => ?_, fun c => ?_, fun m => ?_⟩, fun x => ?_⟩
  · simp only [RingHom.coe_comp, Function.comp_apply, hι]; exact hn x
  · simp only [RingHom.coe_comp, Function.comp_apply, hP c]
  · simp only [RingHom.coe_comp, Function.comp_apply, hβ m]
  · simp only [RingHom.coe_comp, Function.comp_apply, ← map_sub, hι]; exact hd x

theorem norm_sub_le_of_le_of_le_of_le {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E] (a a' b' b : E) {r : ℝ}
    (h1 : ‖a - a'‖ ≤ r) (h2 : ‖a' - b'‖ ≤ r) (h3 : ‖b' - b‖ ≤ r) : ‖a - b‖ ≤ r := by
  have e : a - b = (a - a') + ((a' - b') + (b' - b)) := by abel
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le h1 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 h3)))

theorem norm_sub_le_of_le_of_le {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E] (a c b : E) {r : ℝ}
    (h1 : ‖a - c‖ ≤ r) (h2 : ‖c - b‖ ≤ r) : ‖a - b‖ ≤ r := by
  have e : a - b = (a - c) + (c - b) := by abel
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.TaylorAtGaussPoint

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.TaylorAtGaussPoint

theorem infiniteFiberPartners_of_taylorSystem_of_algIndep (hV0 : TaylorSystemSolutionsFinite.{u}) (hAlgIndepReductions : ExistsAlgIndepReductionsCharP.{u}) (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] : InfiniteFiberPartners.{u} k p := by
  classical
  intro j P _ _ _ G β hH hinf Kh hKcl hKP hKβ hKpart A D ρ'' s hρ'' hsep hHYP
  have hGp : CharP G.E p := Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement.charP_field (k := k) G
  have hρ0 := D.ρ'_pos
  have hρ1 := D.ρ'_lt
  have hal1 : ∀ c : A.kst, c ≠ 0 → ‖A.al c‖ = 1 := fun c hc => by
    have h1 := A.al_le c
    have h2 := A.al_le c⁻¹
    rw [map_inv₀, norm_inv] at h2
    have hpos : 0 < ‖A.al c‖ := norm_pos_iff.2 ((map_ne_zero _).2 hc)
    exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)
  have halP1 : ∀ c : A.kst, ‖D.alP c‖ ≤ 1 := fun c =>
    norm_sub_le_of_le_of_le _ (D.emb (A.al c)) 0 ((D.alP_le c).trans hρ1.le)
      (by rw [sub_zero, D.emb_iso]; exact A.al_le c) |>.trans_eq' (by rw [sub_zero])
  have hs0 : ∀ i, A.al (A.s0 i) ∈ Kh := fun i => by rw [A.al_s0]; exact hKβ _
  obtain ⟨Q0, _, _, _, ξ0, S0, hξ0, hS0inf, hS0p⟩ :=
    Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement.exists_infinite_agreeWithinDistance_of_infinite_fiber (k := k) Desingularization.LogResolution.FiberSystems.ringHomUniqueAndDisplaced Desingularization.LogResolution.FiberSystems.ultrametricInverseFunction G β hH hinf
  have : CharP Q0 p := (RingHom.charP_iff_charP ξ0 p).1 hGp
  obtain ⟨Q1, _, _, _, ι0, y0, hι0, hy0n, hy0g⟩ := exists_gaussPoint_radius_one p Q0 A.e''
  obtain ⟨Om, _, _, _, _, f1, hf1⟩ := Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed Q1
  let e1 : Q0 →+* Om := f1.comp ι0
  have he1 : ∀ x, ‖e1 x‖ = ‖x‖ := fun x => by simp [e1, hf1, hι0]
  let ξ : G.E →+* Om := e1.comp ξ0
  have hξ : ∀ x, ‖ξ x‖ = ‖x‖ := fun x => by simp only [ξ, RingHom.comp_apply, he1]; exact hξ0 x
  let y : Fin A.e'' → Om := fun b => f1 (y0 b)
  have hOmp : CharP Om p := (RingHom.charP_iff_charP ξ p).1 hGp
  obtain ⟨c2, hc2⟩ := hH.big.onto 2 (by norm_num)
  letI : NontriviallyNormedField Om :=
    { (inferInstance : NormedField Om) with
      non_trivial := ⟨ξ (G.ψ (algebraMap P G.O c2)), by
        rw [hξ, Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement.norm_embedding_algebraMap, hc2]; norm_num⟩ }
  let S : Set (G.E →+* Om) := (fun T => e1.comp T) '' S0
  have hSinf : S.Infinite := hS0inf.image fun T _ T' _ h => by
    ext x; exact e1.injective (congrArg (fun g : G.E →+* Om => g x) h)
  have hSp : ∀ T ∈ S, ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d ξ T := by
    rintro _ ⟨T0, hT0, rfl⟩
    obtain ⟨d, hd, hpd⟩ := hS0p T0 hT0
    have hp' := agreeWithinDistance_comp e1 he1 hpd
    refine ⟨d, ?_, hd, hp'⟩
    have h1 := hp'.2 1
    simp only [map_one, sub_self, norm_zero, norm_one, mul_one] at h1
    exact h1
  have hagree : ∀ T ∈ S, ∀ x ∈ Kh, T x = ξ x := fun T hT x hx => by
    obtain ⟨d, -, hd, hpd⟩ := hSp T hT
    exact (hKpart Om ξ T d hd hpd x hx).symm
  have : CharP A.kst p := (RingHom.charP_iff_charP A.al p).2 hGp
  obtain ⟨tk, htk_c, htk_ss, htk_s0⟩ := exists_taylorHom_of_isPBasis (p := p) A.s0 A.ss A.pb
  obtain ⟨cπ, hcπ⟩ := hH.big.onto D.ρ' hρ0.le
  let π' : G.E := G.ψ (algebraMap P G.O cπ)
  have hπ' : ‖π'‖ = D.ρ' := by simp only [π']; rw [Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement.norm_embedding_algebraMap, hcπ]
  let Pf : Subfield G.E := (G.ψ.comp (algebraMap P G.O)).fieldRange
  have hPf_le : Pf ≤ Kh := by rintro _ ⟨c, rfl⟩; exact hKP c
  have hPf_onto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Pf, ‖x‖ = r := fun r hr => by
    obtain ⟨c, hc⟩ := hH.big.onto r hr
    exact ⟨_, ⟨c, rfl⟩, by rw [RingHom.comp_apply, Desingularization.LogResolution.FiberSystems.FiniteFiberAgreement.norm_embedding_algebraMap, hc]⟩
  let V := GaussExtension.toVisibilityData p D tk htk_c htk_ss htk_s0 Pf hPf_le hPf_onto π' hπ' hKcl hs0
  let K1P : Subfield D.KbP := Subfield.closure ((D.EP : Set D.KbP) ∪ (s : Set D.KbP))
  have hHyp : V.HasFiniteFixingExtension K1P ρ'' := by
    refine ⟨fun x hx => Subfield.subset_closure (Or.inl hx),
      ⟨s, fun x hx => (hsep x hx).isIntegral.isAlgebraic, rfl⟩, hρ'', ?_⟩
    intro Om' _ _ _ _ ξ' h hξ' hh hfix b
    have h1 := hHYP Om' ξ' (h.toRingHom.comp ξ') hξ' (fun x => by show ‖h (ξ' x)‖ = ‖x‖; exact (hh _).trans (hξ' x))
      (fun x hx => (hfix x (Subfield.subset_closure (Or.inl hx))).symm)
      (fun a ha => (hfix a (Subfield.subset_closure (Or.inr ha))).symm) b
    rw [norm_sub_rev]
    exact h1
  obtain ⟨L, a, c, haK, -, hunit⟩ := hAlgIndepReductions p V hGp K1P ρ'' hHyp Kh.toSubring (fun x hx => hPf_le hx)
    (fun x hx => hx) (fun x hx ε hε => ⟨x, hx, 1, Kh.toSubring.one_mem, one_ne_zero, by simpa using hε⟩)
  have hy1 : ∀ b, ‖y b‖ ≤ 1 := fun b => by simp only [y, hf1]; exact hy0n b
  have hygen : ∀ F : MvPolynomial (Fin A.e'') G.E, (∀ I, ‖F.coeff I‖ ≤ 1) → (∃ I, ‖F.coeff I‖ = 1) →
      ‖MvPolynomial.eval₂ ξ y F‖ = 1 := by
    rintro F hF1 ⟨I, hI⟩
    have e : MvPolynomial.eval₂ ξ y F = f1 (MvPolynomial.eval₂ ι0 y0 (MvPolynomial.map ξ0 F)) := by
      rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]; rfl
    rw [e, hf1]
    refine le_antisymm (norm_eval₂_le_of_coeff ι0 zero_le_one hy0n _ zero_le_one fun m => ?_) ?_
    · rw [MvPolynomial.coeff_map, hι0, hξ0, one_pow, mul_one]; exact hF1 m
    · have h1 := hy0g (MvPolynomial.map ξ0 F) I
      rwa [MvPolynomial.coeff_map, hξ0, hI] at h1
  let z : (G.E →+* Om) → Fin A.e'' → Om := fun T b => T (A.al (A.ss b)) - ξ (A.al (A.ss b))
  have hzd : ∀ T ∈ S, ∀ d : ℝ, 0 ≤ d → Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d ξ T → ∀ b, ‖z T b‖ ≤ d := fun T _ d hd0 hpd b =>
    (hpd.2 (A.al (A.ss b))).trans (mul_le_of_le_one_right hd0 (A.al_le _))
  have htay : ∀ T ∈ S, ∀ Yv : Fin A.e'' → Om, (∀ b, ‖Yv b‖ ≤ D.ρ') → ∀ cc : A.kst,
      Desingularization.NonarchimedeanAnalysis.evalTsum Yv (MvPowerSeries.map (T.comp A.al) (tk cc)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun b => z T b + Yv b) (MvPowerSeries.map (ξ.comp A.al) (tk cc)) := by
    intro T hT Yv hYv cc
    obtain ⟨d, hd0, hd1, hpT⟩ := hSp T hT
    have hTn : ∀ x, ‖T x‖ = ‖x‖ := fun x => (hpT.1.1 x).2
    have hTal : ∀ c, ‖(T.comp A.al) c‖ ≤ 1 := fun c => by
      rw [RingHom.comp_apply, hTn]; exact A.al_le c
    have hξal : ∀ c, ‖(ξ.comp A.al) c‖ ≤ 1 := fun c => by
      rw [RingHom.comp_apply, hξ]; exact A.al_le c
    have hr1 : max d D.ρ' < 1 := max_lt hd1 hρ1
    have hr0 : 0 ≤ max d D.ρ' := le_max_of_le_left hd0
    have hYv1 : ∀ b, ‖Yv b‖ < 1 := fun b => (hYv b).trans_lt hρ1
    have hw : ∀ b, ‖z T b + Yv b‖ ≤ max d D.ρ' := fun b =>
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hzd T hT d hd0 hpT b) (hYv b))
    have hw1 : ∀ b, ‖z T b + Yv b‖ < 1 := fun b => (hw b).trans_lt hr1
    have key := ringHom_eq_of_eq_on_pBasis A.pb (taylorAt tk (T.comp A.al) hTal Yv hYv1)
      (taylorAt tk (ξ.comp A.al) hξal _ hw1) ?_ ?_ hr1 ?_
    · exact congrArg (fun g : A.kst →+* Om => g cc) key
    · rintro (i | b)
      · simp only [Sum.elim_inl, taylorAt_apply, htk_s0, MvPowerSeries.map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, RingHom.comp_apply]
        exact hagree T hT _ (hs0 i)
      · simp only [Sum.elim_inr, taylorAt_apply, htk_ss, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hYv1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hw1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
        simp only [z, RingHom.comp_apply]
        ring
    · rintro (i | b)
      · simp only [Sum.elim_inl, taylorAt_apply, htk_s0, MvPowerSeries.map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
        exact hTal _
      · simp only [Sum.elim_inr, taylorAt_apply, htk_ss, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hYv1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hTal _) ((hYv b).trans hρ1.le))
    · intro x
      have h1 := norm_taylorAt_sub_le tk htk_c (T.comp A.al) hTal Yv hYv1 hr0 hr1.le
        (fun b => (hYv b).trans (le_max_right _ _)) x
      have h2 := norm_taylorAt_sub_le tk htk_c (ξ.comp A.al) hξal _ hw1 hr0 hr1.le hw x
      have h3 : ‖(T.comp A.al) x - (ξ.comp A.al) x‖ ≤ max d D.ρ' :=
        ((hpT.2 (A.al x)).trans (mul_le_of_le_one_right hd0 (A.al_le _))).trans (le_max_left _ _)
      exact norm_sub_le_of_le_of_le_of_le _ ((T.comp A.al) x) ((ξ.comp A.al) x) _ h1 h3 (by rw [norm_sub_rev]; exact h2)
  let Fs : Fin L → MvPowerSeries (Fin A.e'') Om := fun l => MvPowerSeries.map (ξ.comp A.al) (tk (c l))
  let a' : Fin A.e'' → Fin L → Om := fun i l => ξ (a i l)
  have hZ : ∀ T ∈ S,
      {w : Fin A.e'' → Om | (∀ b, ‖w b - z T b‖ ≤ D.ρ') ∧
        ∀ i, ∑ l, a' i l * Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.eval (Fs l) w = y i}.Finite ∧
      {w : Fin A.e'' → Om | (∀ b, ‖w b - z T b‖ ≤ D.ρ') ∧
        ∀ i, ∑ l, a' i l * Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.eval (Fs l) w = y i}.Nonempty := by
    intro T hT
    obtain ⟨d, hd0, hd1, hpT⟩ := hSp T hT
    have hTn : ∀ x, ‖T x‖ = ‖x‖ := fun x => (hpT.1.1 x).2
    have hcl : ∀ x, x ≠ 0 → ‖T x - ξ x‖ < ‖x‖ := fun x hx =>
      (hpT.2 x).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 hx) hd1)
    obtain ⟨hfin, hne⟩ := hV0 p V hGp K1P ρ'' hHyp L a c hunit Om ξ T y hξ hTn hcl hy1 hygen
    have hterm : ∀ aa : G.E, aa ∈ Kh → ∀ (cc : A.kst) (Yv : Fin A.e'' → Om), (∀ b, ‖Yv b‖ ≤ D.ρ') →
        T aa * Desingularization.NonarchimedeanAnalysis.evalTsum Yv (MvPowerSeries.map (T.comp A.al) (tk cc)) =
          ξ aa * Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.eval (MvPowerSeries.map (ξ.comp A.al) (tk cc)) (fun b => z T b + Yv b) := by
      intro aa haa cc Yv hYv
      rw [hagree T hT aa haa, htay T hT Yv hYv cc, eval_eq_evalTsum]
    have hset : {w : Fin A.e'' → Om | (∀ b, ‖w b - z T b‖ ≤ D.ρ') ∧
        ∀ i, ∑ l, a' i l * Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.eval (Fs l) w = y i} =
        (fun Yv : Fin A.e'' → Om => fun b => z T b + Yv b) ''
          {Yv : Fin V.e'' → Om | (∀ b, ‖Yv b‖ ≤ V.ρ') ∧
            ∀ i, ∑ l, T (a i l) * Desingularization.NonarchimedeanAnalysis.evalTsum Yv (MvPowerSeries.map (T.comp V.al) (V.tk (c l))) = y i} := by
      ext w
      constructor
      · rintro ⟨hw1, hw2⟩
        refine ⟨fun b => w b - z T b, ⟨hw1, fun i => ?_⟩, by funext b; ring⟩
        rw [← hw2 i]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 := hterm (a i l) (haK i l) (c l) (fun b => w b - z T b) hw1
        have e : (fun b => z T b + (w b - z T b)) = w := by funext b; ring
        rw [e] at h1
        exact h1
      · rintro ⟨Yv, ⟨h1, h2⟩, rfl⟩
        refine ⟨fun b => by simp only [add_sub_cancel_left]; exact h1 b, fun i => ?_⟩
        rw [← h2 i]
        refine Finset.sum_congr rfl fun l _ => ?_
        exact (hterm (a i l) (haK i l) (c l) Yv h1).symm
    rw [hset]
    exact ⟨hfin.image _, hne.image _⟩
  let F₀ : Subfield Om := (ξ.comp A.al).fieldRange
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 → ‖x‖ = 1 := by
    rintro _ ⟨cc, rfl⟩ hx
    have hcc : cc ≠ 0 := fun h => hx (by rw [h, map_zero])
    rw [RingHom.comp_apply, hξ, hal1 cc hcc]
  have hFs : ∀ l μ, MvPowerSeries.coeff μ (Fs l) ∈ F₀ := fun l μ => by
    simp only [Fs]
    rw [MvPowerSeries.coeff_map]
    exact ⟨_, rfl⟩
  have hz1 : ∀ T ∈ S, ∀ b, ‖z T b‖ < 1 := fun T hT b => by
    obtain ⟨d, hd0, hd1, hpT⟩ := hSp T hT
    exact (hzd T hT d hd0 hpT b).trans_lt hd1
  obtain ⟨wst, hwst⟩ := exists_infinite_centers_near_of_finite_solutions F₀ hF₀ Fs hFs a' y hρ0 hρ1 S hSinf z hz1 hZ
  let Sc : Set (G.E →+* Om) := {T ∈ S | ∀ b, ‖wst b - z T b‖ ≤ D.ρ'}
  obtain ⟨Q, _, _, _, ι2, y2, hι2, hy2n, hy2g⟩ := exists_gaussPoint_radius_one p Om A.e''
  have : CharP Q p := (RingHom.charP_iff_charP ι2 p).1 hOmp
  let cρ : Om := ξ π'
  have hcρ : ‖ι2 cρ‖ = D.ρ' := by rw [hι2, hξ, hπ']
  let Y0 : Fin A.e'' → Q := fun b => ι2 cρ * y2 b
  have hY0g : ∀ (F : MvPolynomial (Fin A.e'') Om) I,
      ‖ι2 (F.coeff I)‖ * D.ρ' ^ I.degree ≤ ‖MvPolynomial.eval₂ ι2 Y0 F‖ := fun F I => by
    have h1 := norm_coeff_mul_pow_degree_le_eval₂_smul ι2 y2 (fun F I => by rw [hι2]; exact hy2g F I) cρ F I
    rwa [hcρ] at h1
  have hY0n : ∀ b, ‖Y0 b‖ ≤ D.ρ' := fun b => by
    simp only [Y0]
    rw [norm_mul, hcρ]; exact mul_le_of_le_one_right hρ0.le (hy2n b)
  have hext : ∀ T ∈ Sc, ∃ Tp : D.KbP →+* Q, (∀ x, ‖Tp x‖ = ‖x‖) ∧ (∀ x, Tp (D.emb x) = ι2 (T x)) ∧
      ∀ b, Tp (D.Y b) = Y0 b + ι2 (wst b - z T b) := by
    rintro T ⟨hT, hTw⟩
    obtain ⟨d, hd0, hd1, hpT⟩ := hSp T hT
    have hTn : ∀ x, ‖T x‖ = ‖x‖ := fun x => (hpT.1.1 x).2
    have hwn : ∀ b, ‖Y0 b + ι2 (wst b - z T b)‖ ≤ D.ρ' := fun b =>
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hY0n b) (by rw [hι2]; exact hTw b))
    have hwg : ∀ (F : MvPolynomial (Fin A.e'') G.E) I, ‖F.coeff I‖ * D.ρ' ^ I.degree ≤
        ‖MvPolynomial.eval₂ (ι2.comp T) (fun b => Y0 b + ι2 (wst b - z T b)) F‖ := fun F I => by
      have h1 := norm_coeff_mul_pow_degree_le_eval₂_add ι2 hρ0.le Y0 hY0n hY0g (fun b => wst b - z T b)
        (fun b => by rw [hι2]; exact hTw b) (MvPolynomial.map T F) I
      rwa [MvPolynomial.coeff_map, hι2, hTn, MvPolynomial.eval₂_map] at h1
    obtain ⟨Tp, h1, h2, h3⟩ := exists_isometry_gaussField_ext D (ι2.comp T) (fun x => by rw [RingHom.comp_apply, hι2, hTn])
      (fun b => Y0 b + ι2 (wst b - z T b)) hwn hwg
    exact ⟨Tp, h1, h2, h3⟩
  obtain ⟨T1, hT1⟩ := hwst.nonempty
  haveI : Nonempty (D.KbP →+* Q) := ⟨(hext T1 hT1).choose⟩
  choose! Φ hΦn hΦe hΦY using hext
  have hΦc : ∀ T ∈ Sc, (Φ T).comp D.emb = ι2.comp T := fun T hT => by
    ext x; exact hΦe T hT x
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ι2.comp ξ, Φ '' Sc,
    fun x => by rw [RingHom.comp_apply, hι2, hξ], ?_, ?_, ?_⟩
  · have himg : (fun Tp : D.KbP →+* Q => Tp.comp D.emb) '' (Φ '' Sc) = (fun T => ι2.comp T) '' Sc := by
      rw [Set.image_image]
      exact Set.image_congr fun T hT => hΦc T hT
    rw [himg]
    exact hwst.image fun T _ T' _ h => by
      ext x; exact ι2.injective (congrArg (fun g : G.E →+* Q => g x) h)
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨d, -, hd1, hpT⟩ := hSp T hT.1
    refine ⟨hΦn T hT, d, hd1, ?_⟩
    rw [hΦc T hT]
    exact agreeWithinDistance_comp ι2 hι2 hpT
  · rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ x hx
    obtain ⟨d, hd0, hd1, hpT⟩ := hSp T hT.1
    obtain ⟨d', hd0', hd1', hpT'⟩ := hSp T' hT'.1
    have hcont : ∀ U ∈ Sc, Continuous (Φ U) := fun U hU =>
      (AddMonoidHomClass.isometry_of_norm (Φ U) (hΦn U hU)).continuous
    have hAl : (Φ T).comp D.alP = (Φ T').comp D.alP := by
      refine ringHom_eq_of_eq_on_pBasis A.pb _ _ ?_ (fun t => by rw [RingHom.comp_apply, hΦn T hT]; exact halP1 _)
        (r := max D.ρ' (max d d')) (max_lt hρ1 (max_lt hd1 hd1')) fun x => ?_
      · rintro (i | b)
        · simp only [Sum.elim_inl, RingHom.comp_apply, D.alP_s0, hΦe T hT, hΦe T' hT']
          rw [hagree T hT.1 _ (hs0 i), hagree T' hT'.1 _ (hs0 i)]
        · simp only [Sum.elim_inr, RingHom.comp_apply, D.alP_ss, map_add, hΦe T hT, hΦe T' hT', hΦY T hT,
            hΦY T' hT', z, map_sub]
          ring
      · simp only [RingHom.comp_apply]
        refine norm_sub_le_of_le_of_le_of_le _ (Φ T (D.emb (A.al x))) (Φ T' (D.emb (A.al x))) _ ?_ ?_ ?_
        · rw [← map_sub, hΦn T hT]; exact (D.alP_le x).trans (le_max_left _ _)
        · rw [hΦe T hT, hΦe T' hT', ← map_sub, hι2]
          refine norm_sub_le_of_le_of_le _ (ξ (A.al x)) _ ?_ ?_
          · exact ((hpT.2 (A.al x)).trans (mul_le_of_le_one_right hd0 (A.al_le _))).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          · rw [norm_sub_rev]
            exact ((hpT'.2 (A.al x)).trans (mul_le_of_le_one_right hd0' (A.al_le _))).trans
              ((le_max_right _ _).trans (le_max_right _ _))
        · rw [← map_sub, hΦn T' hT', norm_sub_rev]; exact (D.alP_le x).trans (le_max_left _ _)
    have hgen : Subfield.closure ((D.emb '' (Kh : Set G.E)) ∪ Set.range D.alP) ≤
        RingHom.eqLocusField (Φ T) (Φ T') := by
      rw [Subfield.closure_le]
      rintro _ (⟨x, hx, rfl⟩ | ⟨cc, rfl⟩)
      · show Φ T (D.emb x) = Φ T' (D.emb x)
        rw [hΦe T hT, hΦe T' hT', hagree T hT.1 x hx, hagree T' hT'.1 x hx]
      · exact congrArg (fun g : A.kst →+* Q => g cc) hAl
    have hx' : x ∈ closure (Subfield.closure ((D.emb '' (Kh : Set G.E)) ∪ Set.range D.alP) : Set D.KbP) := by
      rw [← D.EP_eq]; exact hx
    exact closure_minimal (fun w hw => hgen hw) (isClosed_eq (hcont T hT) (hcont T' hT')) hx'

theorem infiniteFiberPartners_of_existsIsometricAutMoving (hM : ExistsIsometricAutMoving.{u}) (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    InfiniteFiberPartners.{u} k p :=
  infiniteFiberPartners_of_taylorSystem_of_algIndep taylorSystemSolutionsFinite (existsAlgIndepReductionsCharP_of_existsIsometricAutMoving hM) k p

theorem infiniteFiberPartners (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : InfiniteFiberPartners.{u} k p :=
  infiniteFiberPartners_of_existsIsometricAutMoving existsIsometricAutMoving k p

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
