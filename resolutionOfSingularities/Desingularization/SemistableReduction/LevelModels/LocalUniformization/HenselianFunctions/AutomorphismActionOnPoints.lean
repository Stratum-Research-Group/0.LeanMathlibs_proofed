import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AtlasPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace PointsUnderAutomorphisms
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def mapPointByAut (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (P : BallDynamics.ChartPoint Z) : BallDynamics.ChartPoint Z :=
  (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp P.1, fun i => j (P.2 i))

def IsRestrictionOfPoint (X : ChartTower p K a FF ℓA) (Q : productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : Prop :=
  ∃ (h : productChartRing X.C₁ a ≤ productChartRing X.C₂ a) (π : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π ∧
    Q = π.comp (Subalgebra.inclusion h)

theorem mapPointByAut_symm_mapPointByAut (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (P : BallDynamics.ChartPoint Z) : mapPointByAut Z j.symm (mapPointByAut Z j P) = P := by
  ext <;> simp [mapPointByAut]

theorem mapPointByAut_mapPointByAut_symm (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (P : BallDynamics.ChartPoint Z) : mapPointByAut Z j (mapPointByAut Z j.symm P) = P := by
  ext <;> simp [mapPointByAut]

theorem isCentredPoint_aut_comp {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω} (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (h : IsCentredPoint B x π) : IsCentredPoint B x (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp π) := by
  have hj' : ∀ z, ‖(j : Ω →ₐ[k] Ω) z‖ = ‖z‖ := hj
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hj']; exact h.1 f
  · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hj']; exact h.2 i f hf

theorem inSameUnitBall_aut_comp {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω} (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (π π' : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (h : InSameUnitBall x π π') :
    InSameUnitBall x (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp π) (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp π') := by
  have hj' : ∀ z, ‖(j : Ω →ₐ[k] Ω) z‖ = ‖z‖ := hj
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← map_sub, hj']; exact h.1 f
  · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← map_sub, hj']; exact h.2 i f hf

theorem liesOver_aut_comp (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (π : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (P : BallDynamics.ChartPoint Z)
    (h : BallDynamics.LiesOver Z π P) : BallDynamics.LiesOver Z (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp π) (mapPointByAut Z j P) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun f f₀ f₁ hf e0 e1 => ?_, fun i f₀ f₁ e0 e1 => ?_⟩, fun i f hf => ?_⟩
  · exact congrArg j (h1 f f₀ f₁ hf e0 e1)
  · exact congrArg j (h2 i f₀ f₁ e0 e1)
  · exact congrArg j (h3 i f hf)

theorem sameUnitBall_mapPointByAut (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (P P' : BallDynamics.ChartPoint Z) (h : BallDynamics.SameUnitBall Z P P') : BallDynamics.SameUnitBall Z (mapPointByAut Z j P) (mapPointByAut Z j P') := by
  rcases h with rfl | ⟨π, π', hπ, ho, ho', hs⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, _, isCentredPoint_aut_comp j hj π hπ, liesOver_aut_comp Z j π P ho, liesOver_aut_comp Z j π' P' ho',
      inSameUnitBall_aut_comp j hj π π' hs⟩

theorem isConjugateOverGenericPoint_mapPointByAut (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (ha : ∀ i, j (a i) = a i)
    (P : BallDynamics.ChartPoint Z) (h : BallDynamics.IsConjugateOverGenericPoint Z P) : BallDynamics.IsConjugateOverGenericPoint Z (mapPointByAut Z j P) := by
  obtain ⟨j', hj', ha', ho⟩ := h
  refine ⟨j'.trans j, fun z => by simp [hj, hj'], fun i => by simp [ha', ha], ?_⟩
  have := liesOver_aut_comp Z j _ P ho
  convert this using 1
  ext; simp

theorem le_centerSubalgebra (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : B ≤ localizationAtCenterSubalgebra (normValuation Ω) B := fun b hb =>
  ⟨b, hb, 1, one_mem _, map_one _, (div_one b).symm⟩

theorem productChartRing_algHom_ext {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') (φ ψ : productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hR : ∀ f (hf : f ∈ C.R), φ ⟨f, le_centerSubalgebra _ (le_sup_left (a := C.R) hf)⟩ = ψ ⟨f, le_centerSubalgebra _ (le_sup_left (a := C.R) hf)⟩)
    (ha : ∀ i, φ ⟨a i, le_centerSubalgebra _ (le_sup_right (b := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) (Algebra.subset_adjoin ⟨i, rfl⟩))⟩ =
      ψ ⟨a i, le_centerSubalgebra _ (le_sup_right (b := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) (Algebra.subset_adjoin ⟨i, rfl⟩))⟩) :
    φ = ψ := by
  set B := C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)
  have hB : B ≤ productChartRing C a := le_centerSubalgebra B
  let φB := φ.comp (Subalgebra.inclusion hB)
  let ψB := ψ.comp (Subalgebra.inclusion hB)
  have key : B ≤ (AlgHom.equalizer φB ψB).map B.val := by
    refine sup_le (fun x hx => ⟨⟨x, le_sup_left (a := C.R) hx⟩, hR x hx, rfl⟩) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨a i, le_sup_right (b := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) (Algebra.subset_adjoin ⟨i, rfl⟩)⟩, ha i, rfl⟩
  have hB' : ∀ y : B, φB y = ψB y := fun y => by
    obtain ⟨z, hz, hzy⟩ := key y.2
    have : z = y := Subtype.ext hzy
    rw [← this]; exact hz
  ext ⟨x, hx⟩
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  let G : productChartRing C a := ⟨g, hB hg⟩
  let H : productChartRing C a := ⟨h, hB hh⟩
  let Hi : productChartRing C a := ⟨h⁻¹, ⟨1, one_mem _, h, hh, h1, by rw [one_div]⟩⟩
  have hX : (⟨g / h, ⟨g, hg, h, hh, h1, rfl⟩⟩ : productChartRing C a) = G * Hi := Subtype.ext (by simp [G, Hi, div_eq_mul_inv])
  have hG : φ G = ψ G := hB' ⟨g, hg⟩
  have hH1 : H * Hi = 1 := Subtype.ext (by simp [H, Hi, mul_inv_cancel₀ h0])
  have hHφψ : φ H = ψ H := hB' ⟨h, hh⟩
  have hHi : φ Hi = ψ Hi := by
    have e1 : φ H * φ Hi = 1 := by rw [← map_mul, hH1, map_one]
    have e2 : ψ H * ψ Hi = 1 := by rw [← map_mul, hH1, map_one]
    have hne : φ H ≠ 0 := fun h0' => by rw [h0', zero_mul] at e1; exact zero_ne_one e1
    rw [← hHφψ] at e2
    exact mul_left_cancel₀ hne (e1.trans e2.symm)
  rw [hX, map_mul, map_mul, hG, hHi]

theorem henselianFunction_aut_comp_eq [CompleteSpace Ω] [IsAlgClosed Ω] {A : Type u} [CommRing A] {I : Ideal A}
    {f : (A →+* Ω) → Ω} {a₀ : A} (hf : IsHenselianFunctionWithResidue I f a₀) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (π : A →+* Ω) (hπ : IsAdmissiblePoint I π) : f ((j : Ω →+* Ω).comp π) = j (f π) := by
  obtain ⟨P, z, -, hz⟩ := hf
  obtain ⟨y, hy, -⟩ := henselianFunction_properties.1 A Ω I P π hπ
  have hj' : ∀ z, ‖(j : Ω →+* Ω) z‖ = ‖z‖ := hj
  have hπ' : IsAdmissiblePoint I ((j : Ω →+* Ω).comp π) :=
    ⟨fun x => by rw [RingHom.comp_apply, hj']; exact hπ.1 x,
     fun x hx => by rw [RingHom.comp_apply, hj']; exact hπ.2 x hx⟩
  have hy' : P.IsHenselSolution ((j : Ω →+* Ω).comp π) (fun i => (j : Ω →+* Ω) (y i)) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := congrArg (j : Ω →+* Ω) (hy.1 i)
      rw [map_zero, MvPolynomial.eval₂_comp_left] at this
      exact this
    · rw [RingHom.comp_apply, ← map_sub, hj']; exact hy.2 i
  rw [hz _ hπ' _ hy', hz π hπ y hy]
  exact (MvPolynomial.eval₂_comp_left (j : Ω →+* Ω) π y z).symm

theorem norm_apply_eq_of_isMonomial {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hB : C.R ≤ B)
    (hinv : ∀ e ∈ C.R, normValuation Ω e = 1 → e⁻¹ ∈ B) (π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsCentredPoint B C.x π) (μ : B)
    (hμ : C.IsMonomial (μ : Ω)) : ‖π μ‖ = ‖(μ : Ω)‖ := by
  obtain ⟨γ, hγ, e, he, we, c, hc⟩ := hμ
  obtain ⟨gn, gd, hgd, hg⟩ : ∃ gn gd : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), algebraMap k Ω gd.1 ≠ 0 ∧
      algebraMap k Ω gd.1 * algebraMap k Ω γ = algebraMap k Ω gn.1 := by
    by_cases h : normValuation Ω (algebraMap k Ω γ) ≤ 1
    · exact ⟨⟨γ, h⟩, ⟨1, by simp⟩, by simp, by simp⟩
    · have h' : normValuation Ω (algebraMap k Ω γ⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
      exact ⟨⟨1, by simp⟩, ⟨γ⁻¹, h'⟩, by simpa using hγ, by simp [hγ]⟩
  let cn : B := algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) B gn
  let cd : B := algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) B gd
  have hcn : (cn : Ω) = algebraMap k Ω gn.1 := rfl
  have hcd : (cd : Ω) = algebraMap k Ω gd.1 := rfl
  have pcn : π cn = algebraMap k Ω gn.1 := π.commutes gn
  have pcd : π cd = algebraMap k Ω gd.1 := π.commutes gd
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  let xs : Fin C.r → B := fun i => ⟨C.x i, hB (C.x_mem i).1⟩
  let es : B := ⟨e, hB he⟩
  let esi : B := ⟨e⁻¹, hinv e he we⟩
  let pos : B := ∏ i, xs i ^ (c i).toNat
  let neg : B := ∏ i, xs i ^ (-c i).toNat
  have hpos : (pos : Ω) = ∏ i, C.x i ^ (c i).toNat := by simp [pos, xs]
  have hneg : (neg : Ω) = ∏ i, C.x i ^ (-c i).toNat := by simp [neg, xs]
  have key : ∀ i, C.x i ^ c i * C.x i ^ (-c i).toNat = C.x i ^ (c i).toNat := by
    intro i
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1; omega
  have iden : cd * μ * neg = cn * es * pos := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul]
    rw [hc, hneg, hpos, hcn, hcd, ← hg]
    simp only [← key, Finset.prod_mul_distrib]
    change _ = _ * _ * e * _
    ring
  have e0 : e ≠ 0 := by rintro rfl; simp at we
  have vx : ∀ i, ‖π (xs i)‖ = ‖C.x i‖ := fun i => hπ.2 i (xs i) rfl
  have vpos : ‖π pos‖ = ‖(pos : Ω)‖ := by rw [hpos]; simp only [pos, map_prod, map_pow, norm_prod, norm_pow, vx]
  have vneg : ‖π neg‖ = ‖(neg : Ω)‖ := by rw [hneg]; simp only [neg, map_prod, map_pow, norm_prod, norm_pow, vx]
  have vneg0 : ‖(neg : Ω)‖ ≠ 0 := by
    rw [hneg, norm_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp [hx0 i]
  have hes1 : es * esi = 1 := Subtype.ext (by simp [es, esi, mul_inv_cancel₀ e0])
  have ve : ‖π es‖ = 1 := by
    have h1 : ‖π es‖ * ‖π esi‖ = 1 := by rw [← norm_mul, ← map_mul, hes1, map_one, norm_one]
    have a1 := (hπ.1 es).1
    have a2 := (hπ.1 esi).1
    by_contra hne
    have : ‖π es‖ * ‖π esi‖ < 1 := by
      calc ‖π es‖ * ‖π esi‖ ≤ ‖π es‖ * 1 := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact lt_of_le_of_ne a1 hne
    linarith
  have we' : ‖e‖ = 1 := by have := we; rw [show normValuation Ω e = ‖e‖₊ from rfl] at this; exact congrArg NNReal.toReal this
  have i1 : ‖algebraMap k Ω gd.1‖ * ‖π μ‖ * ‖(neg : Ω)‖ = ‖algebraMap k Ω gn.1‖ * ‖(pos : Ω)‖ := by
    rw [← vneg, ← pcd, ← norm_mul, ← norm_mul, ← map_mul, ← map_mul, iden, map_mul, map_mul, norm_mul, norm_mul, ve, mul_one, vpos, pcn]
  have i2 : ‖algebraMap k Ω gd.1‖ * ‖(μ : Ω)‖ * ‖(neg : Ω)‖ = ‖algebraMap k Ω gn.1‖ * ‖(pos : Ω)‖ := by
    rw [← hcd, ← norm_mul, ← norm_mul, ← Subalgebra.coe_mul, ← Subalgebra.coe_mul, iden, Subalgebra.coe_mul, Subalgebra.coe_mul, norm_mul, norm_mul]
    change _ * ‖e‖ * _ = _; rw [we', mul_one, hcn]
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 hgd) (mul_right_cancel₀ vneg0 (i1.trans i2.symm))

theorem mem_intermediateField_of_mem_ring {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') : ∀ f ∈ C.R, f ∈ K' := by
  obtain ⟨B, hB, hRB⟩ := C.aff
  intro f hf
  have hf' : f ∈ localizationAtCenter (normValuation Ω) B := by rw [← hRB]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem level_subset_of_le (X : ChartTower p K a FF ℓA) {l l' : ℕ} (hl : l ≤ l') : X.Lev l' ⊆ X.Lev l := by
  induction hl with
  | refl => exact le_rfl
  | step _ ih => exact (X.lev_anti _).trans ih

theorem firstChart_ring_le_secondChart_ring (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ X.C₂.R := ((X.h₂ true).le).1.1

theorem productChartRing_firstChart_le_secondChart (X : ChartTower p K a FF ℓA) : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  have hle : X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) :=
    sup_le_sup_right (firstChart_ring_le_secondChart_ring X) _
  exact ⟨g, hle hg, h, hle hh, h1, rfl⟩

theorem mem_level_six_of_isRestrictionOfPoint (X : ChartTower p K a FF ℓA) (Q : productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hQ : IsRestrictionOfPoint X Q) : Q ∈ X.Lev 6 := by
  obtain ⟨h, π, hπ, rfl⟩ := hQ; exact X.lev_top h π hπ

theorem isRestrictionOfPoint_aut_comp (X : ChartTower p K a FF ℓA) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (Q : productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hQ : IsRestrictionOfPoint X Q) : IsRestrictionOfPoint X (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp Q) := by
  obtain ⟨h, π, hπ, rfl⟩ := hQ; exact ⟨h, _, isCentredPoint_aut_comp j hj π hπ, rfl⟩

theorem aut_comp_letterMove [CompleteSpace Ω] [IsAlgClosed Ω] (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (Q : productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hQ : IsRestrictionOfPoint X Q) (b : Bool) (s : Fin X.e → Ω)
    (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) :
    ((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp (X.mΘ b s Q) = X.mΘ b (fun i => j (s i)) (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp Q) := by
  have hL1 : Q ∈ X.Lev 1 := level_subset_of_le X (by norm_num) (mem_level_six_of_isRestrictionOfPoint X Q hQ)
  have hL1' : ((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp Q ∈ X.Lev 1 := level_subset_of_le X (by norm_num) (mem_level_six_of_isRestrictionOfPoint X _ (isRestrictionOfPoint_aut_comp X j hj Q hQ))
  have hs' : ∀ i, ‖j (s i)‖₊ ≤ X.ρ := fun i => by
    have : ‖j (s i)‖₊ = ‖s i‖₊ := NNReal.eq (hj _)
    rw [this]; exact hs i
  obtain ⟨h, π, hπ, rfl⟩ := hQ
  have h₁ : X.C₁.R ≤ productChartRing X.C₁ a := le_sup_left.trans (le_centerSubalgebra _)
  have h₂ : X.C₂.R ≤ productChartRing X.C₂ a := le_sup_left.trans (le_centerSubalgebra _)
  have hjπ := isCentredPoint_aut_comp j hj π hπ
  have e1 := (X.mΘ_eq h h₁ h₂ π hπ).1 b s hs
  have e2 := (X.mΘ_eq h h₁ h₂ _ hjπ).1 b _ hs'
  apply productChartRing_algHom_ext X.C₁
  · intro f hf
    let r : chartSubring X.C₁ := ⟨⟨f, mem_intermediateField_of_mem_ring X.C₁ f hf⟩, hf⟩
    let r₂ : chartSubring X.C₂ := ⟨⟨f, mem_intermediateField_of_mem_ring X.C₁ f hf⟩, firstChart_ring_le_secondChart_ring X hf⟩
    have t1 := RingHom.congr_fun e1 r
    have t2 := RingHom.congr_fun e2 r
    set ρ := restrictToChartRing X.C₂ h₂ π
    set t : Fin X.e → Ω := fun i => ρ X.ν₂ * s i
    have hρ' : restrictToChartRing X.C₂ h₂ (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp π) = (j : Ω →+* Ω).comp ρ := rfl
    have hpt : evalPoint (restrictToChartRing X.C₂ h₂ (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp π)) (fun i => restrictToChartRing X.C₂ h₂ (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp π) X.ν₂ * j (s i))
        = (j : Ω →+* Ω).comp (evalPoint ρ t) := by
      rw [hρ', evalPoint, evalPoint, MvPolynomial.comp_eval₂Hom]
      congr 1; funext i; simp [t, map_mul]
    rw [hpt] at t2
    have hρ1 : ∀ r' : chartSubring X.C₂, ‖ρ r'‖ ≤ 1 ∧ (restrictValuation (normValuation Ω) K (r' : K) < 1 → ‖ρ r'‖ < 1) := fun r' =>
      ⟨(hπ.1 _).1, fun hlt => (hπ.1 _).2 hlt⟩
    have hinv : ∀ e ∈ X.C₂.R, normValuation Ω e = 1 → e⁻¹ ∈ productChartRing X.C₂ a := fun e he we =>
      ⟨1, one_mem _, e, le_sup_left (a := X.C₂.R) he, we, by rw [one_div]⟩
    have hν : ‖ρ X.ν₂‖ = ‖((X.ν₂ : K) : Ω)‖ :=
      norm_apply_eq_of_isMonomial X.C₂ (productChartRing X.C₂ a) h₂ hinv π hπ ⟨_, h₂ X.ν₂.2⟩ (X.h₂ true).mono
    have ht : ∀ i, ‖t i‖ ≤ 1 := fun i => by
      have hν2 := X.ν_le.1
      have hsi := hs i
      show ‖ρ X.ν₂ * s i‖ ≤ 1
      rw [norm_mul, hν]
      have : ‖((X.ν₂ : K) : Ω)‖₊ * ‖s i‖₊ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hsi (by positivity)).trans (by rw [mul_comm]; exact hν2)
      exact_mod_cast this
    have hadm := ExtensionTransfer.isAdmissiblePoint_evalPoint_of_norm_le_one (v := restrictValuation (normValuation Ω) K) (chartSubring X.C₂) ρ hρ1 t ht
    have hq := henselianFunction_aut_comp_eq ((X.h₂ b).hf r r₂ rfl) j hj (evalPoint ρ t) hadm
    change j (X.mΘ b s (π.comp (Subalgebra.inclusion h)) _) = X.mΘ b _ _ _
    have l1 : X.mΘ b s (π.comp (Subalgebra.inclusion h)) ⟨f, le_centerSubalgebra _ (le_sup_left (a := X.C₁.R) hf)⟩ =
      restrictToChartRing X.C₁ h₁ (X.mΘ b s (π.comp (Subalgebra.inclusion h))) r := rfl
    have l2 : X.mΘ b (fun i => j (s i)) ((((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp π).comp (Subalgebra.inclusion h))
        ⟨f, le_centerSubalgebra _ (le_sup_left (a := X.C₁.R) hf)⟩ =
      restrictToChartRing X.C₁ h₁ (X.mΘ b (fun i => j (s i)) ((((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp π).comp (Subalgebra.inclusion h))) r := rfl
    rw [l1, t1, ← hq, ← t2, ← l2]
    rfl
  · intro i
    let fa : productChartRing X.C₁ a := ⟨a i, le_centerSubalgebra _ (le_sup_right (b := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) (Algebra.subset_adjoin ⟨i, rfl⟩))⟩
    have m1 := (X.map_apply_eq_of_eq_param _ hL1 i fa rfl).1 b s hs
    have m2 := (X.map_apply_eq_of_eq_param _ hL1' i fa rfl).1 b _ hs'
    change j (X.mΘ b s (π.comp (Subalgebra.inclusion h)) _) = _
    rw [m1]
    exact m2.symm

end
end PointsUnderAutomorphisms
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
