import Desingularization.LogResolution.StableChartRefinement.NearAutomorphisms
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {p : ℕ} {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {C₁ : ValuationChart (normValuation Ω) K}

noncomputable def towerOfChartPointTower (X₀ : ChartPointTower k Ω p K a FF ℓA Θ Θi C₁) (hT : ShiftLetterData k Ω p K a FF Θ Θi)
    (hθ : X₀.θ < C₁.infLogJacobianNorm ^ 4) (hV : IsValuedFunctionFieldOverGround κg K) (hF : IsFull (normValuation Ω) K) (hG₁ : C₁.IsCenterOfFiniteType κg)
    (hgA : ∀ l, (ℓA l).gr = groundComapSubfield κg K)
    (C₂ C₃ C₄ : ValuationChart (normValuation Ω) K) (hC₂ : X₀.Ctop.IsDominatedBy C₂) (ρ ρA : ℝ≥0) (hρ : 1 < ρ) (hρX : ρ ≤ X₀.ρ)
    (hρA : ρA ≤ X₀.ρ) (νA ν₂ : centerSubring C₂) (ν₃ : centerSubring C₃) (ν₄ : centerSubring C₄) (hνA : ρA * ‖((νA : K) : Ω)‖₊ ≤ 1)
    (hν : ρ * ‖((ν₂ : K) : Ω)‖₊ ≤ 1 ∧ ρ * ‖((ν₃ : K) : Ω)‖₊ ≤ 1 ∧ ρ * ‖((ν₄ : K) : Ω)‖₊ ≤ 1)
    (T₂ : Bool → (MvPolynomial (Fin e) (centerSubring C₂) →+* Ω) → (centerSubring C₁ →+* Ω))
    (T₃ : Bool → (MvPolynomial (Fin e) (centerSubring C₃) →+* Ω) → (centerSubring C₂ →+* Ω))
    (T₄ : (MvPolynomial (Fin e) (centerSubring C₄) →+* Ω) → (centerSubring C₃ →+* Ω))
    (TA : Fin nA → (MvPolynomial (Fin 1) (centerSubring C₂) →+* Ω) → (centerSubring C₁ →+* Ω))
    (h₂ : ∀ b, IsHenselianLetterExtension (if b then Θ else Θi) C₁ C₂ ν₂ (T₂ b))
    (h₃ : ∀ b, IsHenselianLetterExtension (if b then Θ else Θi) C₂ C₃ ν₃ (T₃ b))
    (h₄ : IsHenselianLetterExtension Θ C₃ C₄ ν₄ T₄) (hA : ∀ l, IsHenselianLetterExtension (ℓA l) C₁ C₂ νA (TA l))
    (ratio : ((ν₂ : K) : Ω) / ((ν₃ : K) : Ω) ∈ C₃.R ∧ ((ν₃ : K) : Ω) / ((ν₄ : K) : Ω) ∈ C₄.R)
    (hmeq : ∀ (h : centerSubalgebraSupAdjoin C₁ a ≤ centerSubalgebraSupAdjoin C₂ a) (h₁ : C₁.R ≤ centerSubalgebraSupAdjoin C₁ a) (h₂ : C₂.R ≤ centerSubalgebraSupAdjoin C₂ a) π, IsCentredPoint (centerSubalgebraSupAdjoin C₂ a) C₂.x π →
      (∀ b s, (∀ i, ‖s i‖₊ ≤ ρ) → restrictToCenterSubring C₁ h₁ (X₀.mΘ b s (π.comp (Subalgebra.inclusion h))) =
        T₂ b (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C₂ h₂ π) fun i => restrictToCenterSubring C₂ h₂ π ν₂ * s i)) ∧
      ∀ l c, ‖c‖₊ ≤ ρA → restrictToCenterSubring C₁ h₁ (X₀.mA l c (π.comp (Subalgebra.inclusion h))) =
        TA l (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C₂ h₂ π) fun _ => restrictToCenterSubring C₂ h₂ π νA * c)) :
    ChartTower p K a FF ℓA where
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
  g_mem := fun t f hf => ⟨localHenselization_centerSubalgebraAdjoin_mono hC₂ a (X₀.g_mem t f hf).1, localHenselization_centerSubalgebraAdjoin_mono hC₂ a (X₀.g_mem t f hf).2⟩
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
  moves_apply_eq_of_mem_pointLevel_one := fun Q hQ i f hf => ⟨fun b s hs => (X₀.moves_apply_generator_eq Q hQ i f hf).1 b s (fun i => (hs i).trans hρX),
    (X₀.moves_apply_generator_eq Q hQ i f hf).2.1, fun l' c hc => (X₀.moves_apply_generator_eq Q hQ i f hf).2.2 l' c (hc.trans hρA)⟩
  m_inv := fun Q hQ b => ⟨fun s hs => (X₀.m_inv Q hQ b).1 s (fun i => (hs i).trans hρX), (X₀.m_inv Q hQ b).2⟩
  mΘ_eq := hmeq
  mφ_eq := X₀.mφ_eq C₂ hC₂
  D := X₀.D
  ψ := X₀.ψ
  ψ_mem := fun t l j i => ⟨centerSubalgebraAdjoin_mono hC₂ a (X₀.ψ_mem t l j i).1, localHenselization_centerSubalgebraAdjoin_mono hC₂ a (X₀.ψ_mem t l j i).2⟩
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
  vff := hV
  full := hF
  G₁ := hG₁
  grΘ := ⟨hT.grΘ.1, hT.grΘ.2, hgA⟩

end DominatingCharts
end Desingularization.LogResolution.PushedBall
