import Desingularization.SemistableReduction.StableCharts.NearnessOfActions
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {p : ℕ} {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {C₁ : MonomialChart (normValuation Ω) K}

noncomputable def towerOfLetterTower (X₀ : TowerOverChart k Ω p K a FF ℓA Θ Θi C₁) (hT : ThetaPushAxioms k Ω p K a FF Θ Θi)
    (hθ : X₀.θ < C₁.infLogJacobianValuation ^ 4)
    (C₂ C₃ C₄ : MonomialChart (normValuation Ω) K) (hC₂ : X₀.Ctop.IsDominatedBy C₂) (ρ ρA : ℝ≥0) (hρ : 1 < ρ) (hρX : ρ ≤ X₀.ρ)
    (hρA : ρA ≤ X₀.ρ) (νA ν₂ : chartSubring C₂) (ν₃ : chartSubring C₃) (ν₄ : chartSubring C₄) (hνA : ρA * ‖((νA : K) : Ω)‖₊ ≤ 1)
    (hν : ρ * ‖((ν₂ : K) : Ω)‖₊ ≤ 1 ∧ ρ * ‖((ν₃ : K) : Ω)‖₊ ≤ 1 ∧ ρ * ‖((ν₄ : K) : Ω)‖₊ ≤ 1)
    (T₂ : Bool → (MvPolynomial (Fin e) (chartSubring C₂) →+* Ω) → (chartSubring C₁ →+* Ω))
    (T₃ : Bool → (MvPolynomial (Fin e) (chartSubring C₃) →+* Ω) → (chartSubring C₂ →+* Ω))
    (T₄ : (MvPolynomial (Fin e) (chartSubring C₄) →+* Ω) → (chartSubring C₃ →+* Ω))
    (TA : Fin nA → (MvPolynomial (Fin 1) (chartSubring C₂) →+* Ω) → (chartSubring C₁ →+* Ω))
    (h₂ : ∀ b, IsMonomialActionExtension (if b then Θ else Θi) C₁ C₂ ν₂ (T₂ b))
    (h₃ : ∀ b, IsMonomialActionExtension (if b then Θ else Θi) C₂ C₃ ν₃ (T₃ b))
    (h₄ : IsMonomialActionExtension Θ C₃ C₄ ν₄ T₄) (hA : ∀ l, IsMonomialActionExtension (ℓA l) C₁ C₂ νA (TA l))
    (ratio : ((ν₂ : K) : Ω) / ((ν₃ : K) : Ω) ∈ C₃.R ∧ ((ν₃ : K) : Ω) / ((ν₄ : K) : Ω) ∈ C₄.R)
    (hmeq : ∀ (h : productChartRing C₁ a ≤ productChartRing C₂ a) (h₁ : C₁.R ≤ productChartRing C₁ a) (h₂ : C₂.R ≤ productChartRing C₂ a) π, IsCentredPoint (productChartRing C₂ a) C₂.x π →
      (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → restrictToChartRing C₁ h₁ (X₀.mΘ b s (π.comp (Subalgebra.inclusion h))) =
        T₂ b (Desingularization.HenselianFunctions.evalPoint (restrictToChartRing C₂ h₂ π) fun i => restrictToChartRing C₂ h₂ π ν₂ * s i)) ∧
      ∀ l c, ‖c‖₊ ≤ ρA → restrictToChartRing C₁ h₁ (X₀.mA l c (π.comp (Subalgebra.inclusion h))) =
        TA l (Desingularization.HenselianFunctions.evalPoint (restrictToChartRing C₂ h₂ π) fun _ => restrictToChartRing C₂ h₂ π νA * c)) :
    ChartTowerData p K a FF ℓA where
  e := e
  Θ := Θ
  Θi := Θi
  C₁ := C₁
  C₂ := C₂
  C₃ := C₃
  C₄ := C₄
  ρ := ρ
  ρ_gt := hρ
  ρA := ρA
  νA := νA
  νA_le := hνA
  ν₂ := ν₂
  ν₃ := ν₃
  ν₄ := ν₄
  ν_le := hν
  T₂ := T₂
  T₃ := T₃
  T₄ := T₄
  TA := TA
  h₂ := h₂
  h₃ := h₃
  h₄ := h₄
  hA := hA
  ratio := ratio
  notNull := hT.notNull K.val (fun _ => rfl)
  zero := isNear_act_zero hT
  g_mem := fun t f hf => ⟨localHenselization_productChartRing_mono hC₂ a (X₀.g_mem t f hf).1, localHenselization_productChartRing_mono hC₂ a (X₀.g_mem t f hf).2⟩
  θ := X₀.θ
  θ_lt := hθ
  Lev := X₀.Lev
  lev_anti := X₀.lev_anti
  lev_pt := X₀.lev_pt
  lev_top := fun h π hπ => X₀.lev_top C₂ hC₂ h π hπ
  mΘ := X₀.mΘ
  mφ := X₀.mφ
  mA := X₀.mA
  m_lev := fun l hl Q hQ => ⟨fun b s hs => (X₀.m_lev l hl Q hQ).1 b s (fun i => (hs i).trans hρX),
    (X₀.m_lev l hl Q hQ).2.1, fun l' c hc => (X₀.m_lev l hl Q hQ).2.2 l' c (hc.trans hρA)⟩
  moves_apply_coordinate_eq := fun Q hQ i f hf => ⟨fun b s hs => (X₀.moves_apply_coordinate_eq Q hQ i f hf).1 b s (fun i => (hs i).trans hρX),
    (X₀.moves_apply_coordinate_eq Q hQ i f hf).2.1, fun l' c hc => (X₀.moves_apply_coordinate_eq Q hQ i f hf).2.2 l' c (hc.trans hρA)⟩
  m_inv := fun Q hQ b => ⟨fun s hs => (X₀.m_inv Q hQ b).1 s (fun i => (hs i).trans hρX), (X₀.m_inv Q hQ b).2⟩
  mΘ_eq := hmeq
  mφ_eq := X₀.mφ_eq C₂ hC₂
  D := X₀.D
  ψ := X₀.ψ
  ψ_mem := fun t l j i => ⟨productChartRing_mono hC₂ a (X₀.ψ_mem t l j i).1, localHenselization_productChartRing_mono hC₂ a (X₀.ψ_mem t l j i).2⟩
  ψ_deg := X₀.ψ_deg
  ψ_lead := X₀.ψ_lead
  Psi := X₀.Psi
  psi_def := X₀.psi_def C₂ hC₂
  Close := X₀.Close
  close_def := X₀.close_def
  close_add := fun Q hQ s c hs hc =>
    X₀.close_add Q hQ s c (fun i => (hs i).trans hρX) (fun i => (hc i).trans hρX)
  close_φ := fun Q hQ t s s' hs hs' hP =>
    X₀.close_φ Q hQ t s s' (fun i => (hs i).trans hρX) (fun i => (hs' i).trans hρX) hP
  close_k := fun Q hQ t s s' hs hs' hP =>
    X₀.close_k Q hQ t s s' (fun i => (hs i).trans hρX) (fun i => (hs' i).trans hρX) hP
  close_A := fun Q hQ l s c hs hc =>
    X₀.close_A Q hQ l s c (fun i => (hs i).trans hρX) (hc.trans hρA)

end DominatingCharts
end Desingularization.SemistableReduction.FormalFlows
