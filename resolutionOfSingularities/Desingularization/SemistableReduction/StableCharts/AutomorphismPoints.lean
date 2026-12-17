import Desingularization.SemistableReduction.StableCharts.UnitBallDynamics
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.SemistableReduction.StableCharts.CenteredPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def autPoint (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (P : TowerExtensions.Point Z) : TowerExtensions.Point Z :=
  ((j : Ω →ₐ[k] Ω).comp P.1, fun i => j (P.2 i))

def IsRestrictionOfSecondChartPoint (X : ChartTowerData p K a FF ℓA) (Q : productChartRing X.C₁ a →ₐ[k] Ω) : Prop :=
  ∃ (h : productChartRing X.C₁ a ≤ productChartRing X.C₂ a) (π : productChartRing X.C₂ a →ₐ[k] Ω), IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π ∧
    Q = π.comp (Subalgebra.inclusion h)

theorem autPoint_symm_autPoint (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (P : TowerExtensions.Point Z) : autPoint Z j.symm (autPoint Z j P) = P := by
  ext <;> simp [autPoint]

theorem autPoint_autPoint_symm (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (P : TowerExtensions.Point Z) : autPoint Z j (autPoint Z j.symm P) = P := by
  ext <;> simp [autPoint]

theorem isCenteredPoint_comp {B : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (π : B →ₐ[k] Ω) (h : IsCentredPoint B x π) : IsCentredPoint B x ((j : Ω →ₐ[k] Ω).comp π) := by
  have hj' : ∀ z, ‖(j : Ω →ₐ[k] Ω) z‖ = ‖z‖ := hj
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · simp only [AlgHom.comp_apply, hj']; exact h.1 f
  · simp only [AlgHom.comp_apply, hj']; exact h.2 i f hf

theorem inUnitBallOf_comp {B : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (π π' : B →ₐ[k] Ω) (h : InUnitBallOf x π π') :
    InUnitBallOf x ((j : Ω →ₐ[k] Ω).comp π) ((j : Ω →ₐ[k] Ω).comp π') := by
  have hj' : ∀ z, ‖(j : Ω →ₐ[k] Ω) z‖ = ‖z‖ := hj
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · simp only [AlgHom.comp_apply, ← map_sub, hj']; exact h.1 f
  · simp only [AlgHom.comp_apply, ← map_sub, hj']; exact h.2 i f hf

theorem liesOver_comp_autPoint (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (π : productChartRing Z.R₁ a →ₐ[k] Ω) (P : TowerExtensions.Point Z)
    (h : TowerExtensions.LiesOver Z π P) : TowerExtensions.LiesOver Z ((j : Ω →ₐ[k] Ω).comp π) (autPoint Z j P) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun f f₀ f₁ hf e0 e1 => ?_, fun i f₀ f₁ e0 e1 => ?_⟩, fun i f hf => ?_⟩
  · exact congrArg j (h1 f f₀ f₁ hf e0 e1)
  · exact congrArg j (h2 i f₀ f₁ e0 e1)
  · exact congrArg j (h3 i f hf)

theorem sameUnitBall_autPoint (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (P P' : TowerExtensions.Point Z) (h : TowerExtensions.SameUnitBall Z P P') : TowerExtensions.SameUnitBall Z (autPoint Z j P) (autPoint Z j P') := by
  rcases h with rfl | ⟨π, π', hπ, ho, ho', hs⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, _, isCenteredPoint_comp j hj π hπ, liesOver_comp_autPoint Z j π P ho, liesOver_comp_autPoint Z j π' P' ho',
      inUnitBallOf_comp j hj π π' hs⟩

theorem isConjugateOfIdentity_autPoint (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (ha : ∀ i, j (a i) = a i)
    (P : TowerExtensions.Point Z) (h : TowerExtensions.IsConjugateOfLaterIdentity Z P) : TowerExtensions.IsConjugateOfLaterIdentity Z (autPoint Z j P) := by
  obtain ⟨j', hj', ha', ho⟩ := h
  refine ⟨j'.trans j, fun z => by simp [hj, hj'], fun i => by simp [ha', ha], ?_⟩
  have := liesOver_comp_autPoint Z j _ P ho
  convert this using 1
  ext; simp

theorem le_centerSubalgebra (B : Subalgebra k Ω) : B ≤ localizationAtCenterSubalgebra (normValuation Ω) B := fun b hb =>
  ⟨b, hb, 1, one_mem _, map_one _, (div_one b).symm⟩

theorem algHom_productChartRing_ext {K' : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K') (φ ψ : productChartRing C a →ₐ[k] Ω)
    (hR : ∀ f (hf : f ∈ C.R), φ ⟨f, le_centerSubalgebra _ (le_sup_left (a := C.R) hf)⟩ = ψ ⟨f, le_centerSubalgebra _ (le_sup_left (a := C.R) hf)⟩)
    (ha : ∀ i, φ ⟨a i, le_centerSubalgebra _ (le_sup_right (b := Algebra.adjoin k (Set.range a)) (Algebra.subset_adjoin ⟨i, rfl⟩))⟩ =
      ψ ⟨a i, le_centerSubalgebra _ (le_sup_right (b := Algebra.adjoin k (Set.range a)) (Algebra.subset_adjoin ⟨i, rfl⟩))⟩) :
    φ = ψ := by
  set B := C.R ⊔ Algebra.adjoin k (Set.range a)
  have hB : B ≤ productChartRing C a := le_centerSubalgebra B
  let φB := φ.comp (Subalgebra.inclusion hB)
  let ψB := ψ.comp (Subalgebra.inclusion hB)
  have key : B ≤ (AlgHom.equalizer φB ψB).map B.val := by
    refine sup_le (fun x hx => ⟨⟨x, le_sup_left (a := C.R) hx⟩, hR x hx, rfl⟩) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨a i, le_sup_right (b := Algebra.adjoin k (Set.range a)) (Algebra.subset_adjoin ⟨i, rfl⟩)⟩, ha i, rfl⟩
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

theorem apply_comp_eq_of_isHenselianFunctionWithResidue [CompleteSpace Ω] [IsAlgClosed Ω] {A : Type u} [CommRing A] {I : Ideal A}
    {f : (A →+* Ω) → Ω} {a₀ : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a₀) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (π : A →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) : f ((j : Ω →+* Ω).comp π) = j (f π) := by
  obtain ⟨P, z, -, hz⟩ := hf
  obtain ⟨y, hy, -⟩ := Desingularization.HenselianFunctions.henselian_function_axioms.1 A Ω I P π hπ
  have hj' : ∀ z, ‖(j : Ω →+* Ω) z‖ = ‖z‖ := hj
  have hπ' : Desingularization.HenselianFunctions.IsAdmissible I ((j : Ω →+* Ω).comp π) :=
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

theorem norm_apply_monomial_eq {K' : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K') (B : Subalgebra k Ω) (hB : C.R ≤ B)
    (hinv : ∀ e ∈ C.R, normValuation Ω e = 1 → e⁻¹ ∈ B) (π : B →ₐ[k] Ω) (hπ : IsCentredPoint B C.x π) (μ : B)
    (hμ : C.IsMonomial (μ : Ω)) : ‖π μ‖ = ‖(μ : Ω)‖ := by
  obtain ⟨e, he, we, c, hc⟩ := hμ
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
  have iden : μ * neg = es * pos := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul]
    rw [hc, hneg, hpos, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [key]; rfl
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
  have i1 : ‖π μ‖ * ‖(neg : Ω)‖ = ‖(pos : Ω)‖ := by
    rw [← vneg, ← norm_mul, ← map_mul, iden, map_mul, norm_mul, ve, one_mul, vpos]
  have i2 : ‖(μ : Ω)‖ * ‖(neg : Ω)‖ = ‖(pos : Ω)‖ := by
    rw [← norm_mul, ← Subalgebra.coe_mul, iden, Subalgebra.coe_mul, norm_mul]
    change ‖e‖ * _ = _; rw [we', one_mul]
  exact mul_right_cancel₀ vneg0 (i1.trans i2.symm)

theorem mem_of_mem_localRing {K' : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K') : ∀ f ∈ C.R, f ∈ K' := by
  obtain ⟨B, hB, hRB⟩ := C.aff
  intro f hf
  have hf' : f ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hRB]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem pointLevel_subset_of_le (X : ChartTowerData p K a FF ℓA) {l l' : ℕ} (hl : l ≤ l') : X.Lev l' ⊆ X.Lev l := by
  induction hl with
  | refl => exact le_rfl
  | step _ ih => exact (X.lev_anti _).trans ih

theorem firstChart_localRing_le_secondChart (X : ChartTowerData p K a FF ℓA) : X.C₁.R ≤ X.C₂.R := ((X.h₂ true).le).1.1

theorem productChartRing_first_le_second (X : ChartTowerData p K a FF ℓA) : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  have hle : X.C₁.R ⊔ Algebra.adjoin k (Set.range a) ≤ X.C₂.R ⊔ Algebra.adjoin k (Set.range a) :=
    sup_le_sup_right (firstChart_localRing_le_secondChart X) _
  exact ⟨g, hle hg, h, hle hh, h1, rfl⟩

theorem mem_pointLevel_six_of_isRestrictionOfSecondChartPoint (X : ChartTowerData p K a FF ℓA) (Q : productChartRing X.C₁ a →ₐ[k] Ω) (hQ : IsRestrictionOfSecondChartPoint X Q) : Q ∈ X.Lev 6 := by
  obtain ⟨h, π, hπ, rfl⟩ := hQ; exact X.lev_top h π hπ

theorem isRestrictionOfSecondChartPoint_comp (X : ChartTowerData p K a FF ℓA) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (Q : productChartRing X.C₁ a →ₐ[k] Ω)
    (hQ : IsRestrictionOfSecondChartPoint X Q) : IsRestrictionOfSecondChartPoint X ((j : Ω →ₐ[k] Ω).comp Q) := by
  obtain ⟨h, π, hπ, rfl⟩ := hQ; exact ⟨h, _, isCenteredPoint_comp j hj π hπ, rfl⟩

theorem comp_letterMove [CompleteSpace Ω] [IsAlgClosed Ω] (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (Q : productChartRing X.C₁ a →ₐ[k] Ω) (hQ : IsRestrictionOfSecondChartPoint X Q) (b : Bool) (s : Fin X.e → Ω)
    (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) :
    (j : Ω →ₐ[k] Ω).comp (X.mΘ b s Q) = X.mΘ b (fun i => j (s i)) ((j : Ω →ₐ[k] Ω).comp Q) := by
  have hL1 : Q ∈ X.Lev 1 := pointLevel_subset_of_le X (by norm_num) (mem_pointLevel_six_of_isRestrictionOfSecondChartPoint X Q hQ)
  have hL1' : (j : Ω →ₐ[k] Ω).comp Q ∈ X.Lev 1 := pointLevel_subset_of_le X (by norm_num) (mem_pointLevel_six_of_isRestrictionOfSecondChartPoint X _ (isRestrictionOfSecondChartPoint_comp X j hj Q hQ))
  have hs' : ∀ i, ‖j (s i)‖₊ ≤ X.ρ := fun i => by
    have : ‖j (s i)‖₊ = ‖s i‖₊ := NNReal.eq (hj _)
    rw [this]; exact hs i
  obtain ⟨h, π, hπ, rfl⟩ := hQ
  have h₁ : X.C₁.R ≤ productChartRing X.C₁ a := le_sup_left.trans (le_centerSubalgebra _)
  have h₂ : X.C₂.R ≤ productChartRing X.C₂ a := le_sup_left.trans (le_centerSubalgebra _)
  have hjπ := isCenteredPoint_comp j hj π hπ
  have e1 := (X.mΘ_eq h h₁ h₂ π hπ).1 b s hs
  have e2 := (X.mΘ_eq h h₁ h₂ _ hjπ).1 b _ hs'
  apply algHom_productChartRing_ext X.C₁
  · intro f hf
    let r : chartSubring X.C₁ := ⟨⟨f, mem_of_mem_localRing X.C₁ f hf⟩, hf⟩
    let r₂ : chartSubring X.C₂ := ⟨⟨f, mem_of_mem_localRing X.C₁ f hf⟩, firstChart_localRing_le_secondChart X hf⟩
    have t1 := RingHom.congr_fun e1 r
    have t2 := RingHom.congr_fun e2 r
    set ρ := restrictToChartRing X.C₂ h₂ π
    set t : Fin X.e → Ω := fun i => ρ X.ν₂ * s i
    have hρ' : restrictToChartRing X.C₂ h₂ ((j : Ω →ₐ[k] Ω).comp π) = (j : Ω →+* Ω).comp ρ := rfl
    have hpt : Desingularization.HenselianFunctions.evalPoint (restrictToChartRing X.C₂ h₂ ((j : Ω →ₐ[k] Ω).comp π)) (fun i => restrictToChartRing X.C₂ h₂ ((j : Ω →ₐ[k] Ω).comp π) X.ν₂ * j (s i))
        = (j : Ω →+* Ω).comp (Desingularization.HenselianFunctions.evalPoint ρ t) := by
      rw [hρ', Desingularization.HenselianFunctions.evalPoint, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.comp_eval₂Hom]
      congr 1; funext i; simp [t, map_mul]
    rw [hpt] at t2
    have hρ1 : ∀ r' : chartSubring X.C₂, ‖ρ r'‖ ≤ 1 ∧ (Desingularization.restrict (normValuation Ω) K (r' : K) < 1 → ‖ρ r'‖ < 1) := fun r' =>
      ⟨(hπ.1 _).1, fun hlt => (hπ.1 _).2 hlt⟩
    have hinv : ∀ e ∈ X.C₂.R, normValuation Ω e = 1 → e⁻¹ ∈ productChartRing X.C₂ a := fun e he we =>
      ⟨1, one_mem _, e, le_sup_left (a := X.C₂.R) he, we, by rw [one_div]⟩
    have hν : ‖ρ X.ν₂‖ = ‖((X.ν₂ : K) : Ω)‖ :=
      norm_apply_monomial_eq X.C₂ (productChartRing X.C₂ a) h₂ hinv π hπ ⟨_, h₂ X.ν₂.2⟩ (X.h₂ true).mono
    have ht : ∀ i, ‖t i‖ ≤ 1 := fun i => by
      have hν2 := X.ν_le.1
      have hsi := hs i
      show ‖ρ X.ν₂ * s i‖ ≤ 1
      rw [norm_mul, hν]
      have : ‖((X.ν₂ : K) : Ω)‖₊ * ‖s i‖₊ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hsi (by positivity)).trans (by rw [mul_comm]; exact hν2)
      exact_mod_cast this
    have hadm := HenselianExtensionMap.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₂) ρ hρ1 t ht
    have hq := apply_comp_eq_of_isHenselianFunctionWithResidue ((X.h₂ b).hf r r₂ rfl) j hj (Desingularization.HenselianFunctions.evalPoint ρ t) hadm
    change j (X.mΘ b s (π.comp (Subalgebra.inclusion h)) _) = X.mΘ b _ _ _
    have l1 : X.mΘ b s (π.comp (Subalgebra.inclusion h)) ⟨f, le_centerSubalgebra _ (le_sup_left (a := X.C₁.R) hf)⟩ =
      restrictToChartRing X.C₁ h₁ (X.mΘ b s (π.comp (Subalgebra.inclusion h))) r := rfl
    have l2 : X.mΘ b (fun i => j (s i)) (((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion h))
        ⟨f, le_centerSubalgebra _ (le_sup_left (a := X.C₁.R) hf)⟩ =
      restrictToChartRing X.C₁ h₁ (X.mΘ b (fun i => j (s i)) (((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion h))) r := rfl
    rw [l1, t1, ← hq, ← t2, ← l2]
    rfl
  · intro i
    let fa : productChartRing X.C₁ a := ⟨a i, le_centerSubalgebra _ (le_sup_right (b := Algebra.adjoin k (Set.range a)) (Algebra.subset_adjoin ⟨i, rfl⟩))⟩
    have m1 := (X.moves_apply_coordinate_eq _ hL1 i fa rfl).1 b s hs
    have m2 := (X.moves_apply_coordinate_eq _ hL1' i fa rfl).1 b _ hs'
    change j (X.mΘ b s (π.comp (Subalgebra.inclusion h)) _) = _
    rw [m1]
    exact m2.symm

end
end AutomorphismPoints
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
