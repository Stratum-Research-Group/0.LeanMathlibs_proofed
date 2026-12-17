import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ConjugationProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem isGaussTuple_mono {F F' : IntermediateField k Ω} (h : F' ≤ F) {N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) F.val a r) : IsGaussTuple (normValuation Ω) F'.val a r := by
  refine ⟨hG.1, fun p d => ?_⟩
  have h2 := hG.2 (MvPolynomial.map (inclusion h).toRingHom p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h2
  exact h2

theorem norm_lt_one_of_normValuation_lt_one {x : Ω} (h : normValuation Ω x < 1) : ‖x‖ < 1 := by
  have h' : ‖x‖₊ < 1 := h
  exact_mod_cast h'

theorem norm_eq_of_normValuation_eq {x y : Ω} (h : normValuation Ω x = normValuation Ω y) : ‖x‖ = ‖y‖ := by
  have h' : ‖x‖₊ = ‖y‖₊ := h
  exact congrArg NNReal.toReal h'

theorem norm_le_one_of_normValuation_le_one {x : Ω} (h : normValuation Ω x ≤ 1) : ‖x‖ ≤ 1 := by
  have h' : ‖x‖₊ ≤ 1 := h
  exact_mod_cast h'

theorem valuation_apply_lt_one_of_isInUnitBall {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (hb : IsInUnitBall (normValuation Ω) S x π) (f : S) (hf : normValuation Ω (f : Ω) < 1) : normValuation Ω (π f) < 1 := by
  have h1 := hb.1 f
  have : π f = (π f - f) + f := by ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 hf)

theorem preservesBallNorms_of_familyPoint_conj (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω))
    (J : Set (Fin n)) (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hH : StabilityHypotheses Z D J R₀ A₀)
    (S S₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)))
    (hS₀ : (S₀ : Set Ω) = localHenselization (normValuation Ω) R₀.R) (hV : ∀ i, BallDynamics.allVars Z i ∈ S₀) (t : Fin n) (h : Ω ≃ₐ[k] Ω)
    (hi : ∀ y, ‖h y‖ = ‖y‖) (bb : Bool)
    (hh : ∀ f ∈ X.C₁.R, h f = (if bb then (FF t).g else (FF t).g.symm) f)
    (hfix : ∀ i, h (BallDynamics.allVars Z i) = BallDynamics.allVars Z i)
    (hconj : ∀ P ∈ D.domain (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u), ∃ P'' ∈ D.domain (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u),
      familyPoint Z bb t P = mapPointByAut Z h P'') : PreservesBallNorms R₀ A₀ S S₀ h := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -⟩ := id hH
  obtain ⟨hBI, -, hA₀, hMo, hC2⟩ := stabilityHypotheses_domainEqUnitBall_and hH
  intro π hπ
  have hS₀S : S₀ ≤ S := fun f hf => by
    rw [← SetLike.mem_coe, hS]; rw [← SetLike.mem_coe, hS₀] at hf; exact localHenselization_mono _ le_sup_left hf
  have hC12 : ∀ f ∈ X.C₁.R, f ∈ X.C₂.R := fun f hf => (X.h₂ true).le.1.1 hf
  have hC1 : ∀ f ∈ X.C₁.R, f ∈ R₀.R := fun f hf => hC2 (hC12 f hf)
  have hRS₀ : R₀.R ≤ S₀ := fun f hf => by rw [← SetLike.mem_coe, hS₀]; exact mem_localHenselization_of_mem _ _ f hf
  have hL2 : localHenselization (normValuation Ω) (productChartRing X.C₂ a) ⊆ S := by
    rw [localHenselization_centerSubalgebra, hS]; exact localHenselization_mono _ (sup_le_sup_right (fun f hf => hC2 hf) _)
  have hRaS : productChartRing X.C₁ a ≤ S := fun f hf => by
    rw [← SetLike.mem_coe, hS]
    have : f ∈ localHenselization (normValuation Ω) (productChartRing X.C₁ a) := mem_localHenselization_of_mem _ _ f hf
    rw [localHenselization_centerSubalgebra] at this
    exact localHenselization_mono _ (sup_le_sup_right (fun f hf => hC1 f hf) _) this
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂⟩ := exists_subalgebra_eq_localHenselization_sup_adjoin hP1 hLF K X.C₂ a hGK
  have hS₂' : (S₂ : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) := by rw [hS₂, localHenselization_centerSubalgebra]
  have hS₂S : S₂ ≤ S := fun f hf => hL2 (by rw [← hS₂']; exact hf)
  have hRa2 : productChartRing X.C₁ a ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂']
    have : f ∈ localHenselization (normValuation Ω) (productChartRing X.C₁ a) := mem_localHenselization_of_mem _ _ f hf
    rw [localHenselization_centerSubalgebra] at this ⊢
    exact localHenselization_mono _ (sup_le_sup_right (fun f hf => hC12 f hf) _) this
  have hS1 : ∀ f ∈ S, normValuation Ω f ≤ 1 := by
    obtain ⟨C', hC', -⟩ := hP1 _ R₀ N a hGa
    obtain ⟨⟨S', hS', -, h1, -⟩, -⟩ := hLF _ C'
    intro f hf
    apply h1
    rw [← SetLike.mem_coe, hS', hC', localHenselization_centerSubalgebra, ← hS]; exact hf
  let π₀ : S₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := π.comp (Subalgebra.inclusion hS₀S)
  have hπ₀ : IsInUnitBall (normValuation Ω) S₀ R₀.x π₀ :=
    ⟨fun f => hπ.1 (Subalgebra.inclusion hS₀S f), fun i f hf => hπ.2 i (Subalgebra.inclusion hS₀S f) hf⟩
  have hVS : ∀ i, BallDynamics.allVars Z i ∈ S := fun i => hS₀S (hV i)
  let P : BallDynamics.ChartPoint Z := (π.comp (Subalgebra.inclusion hRaS), fun i => π ⟨BallDynamics.allVars Z i, hVS i⟩)
  have hP : P ∈ D.domain (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    refine (hBI S₀ hS₀ P).mpr ⟨π₀, hπ₀, fun f z hfz => ?_, fun i f hf => ?_, fun i z hz => ?_⟩
    · show π (Subalgebra.inclusion hRaS f) = π (Subalgebra.inclusion hS₀S z)
      congr 1; exact Subtype.ext hfz
    · have e : ((Subalgebra.inclusion hRaS f : S) : Ω) = a i := hf
      have : normValuation Ω (π (Subalgebra.inclusion hRaS f) - a i) < 1 := by rw [← e]; exact hπ.1 _
      exact norm_lt_one_of_normValuation_lt_one this
    · show π ⟨_, _⟩ = π (Subalgebra.inclusion hS₀S z)
      congr 1; exact Subtype.ext hz.symm
  obtain ⟨P'', hP'', e⟩ := hconj P hP
  obtain ⟨π'', hπ'', h1, -, h2⟩ := (hBI S₀ hS₀ P'').mp hP''
  refine ⟨π'', hπ'', ?_⟩
  have e1 : ∀ f, (familyPoint Z bb t P).1 f = (mapPointByAut Z h P'').1 f := fun f => by rw [e]
  have e2 : ∀ i, (familyPoint Z bb t P).2 i = (mapPointByAut Z h P'').2 i := fun i => by rw [e]
  let M : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω :=
    { carrier := {f | ∃ (hf₀ : f ∈ S₀) (hf' : h f ∈ S), π ⟨h f, hf'⟩ = h (π'' ⟨f, hf₀⟩)}
      mul_mem' := by
        rintro x y ⟨hx₀, hx', ex⟩ ⟨hy₀, hy', ey⟩
        have hxy' : h (x * y) ∈ S := by rw [map_mul]; exact mul_mem hx' hy'
        refine ⟨mul_mem hx₀ hy₀, hxy', ?_⟩
        calc π ⟨h (x * y), hxy'⟩ = π ⟨h x, hx'⟩ * π ⟨h y, hy'⟩ := by
              rw [← map_mul]; congr 1; exact Subtype.ext (map_mul h x y)
          _ = h (π'' ⟨x, hx₀⟩) * h (π'' ⟨y, hy₀⟩) := by rw [ex, ey]
          _ = h (π'' ⟨x * y, mul_mem hx₀ hy₀⟩) := by rw [← map_mul, ← map_mul]; rfl
      add_mem' := by
        rintro x y ⟨hx₀, hx', ex⟩ ⟨hy₀, hy', ey⟩
        have hxy' : h (x + y) ∈ S := by rw [map_add]; exact add_mem hx' hy'
        refine ⟨add_mem hx₀ hy₀, hxy', ?_⟩
        calc π ⟨h (x + y), hxy'⟩ = π ⟨h x, hx'⟩ + π ⟨h y, hy'⟩ := by
              rw [← map_add]; congr 1; exact Subtype.ext (map_add h x y)
          _ = h (π'' ⟨x, hx₀⟩) + h (π'' ⟨y, hy₀⟩) := by rw [ex, ey]
          _ = h (π'' ⟨x + y, add_mem hx₀ hy₀⟩) := by rw [← map_add, ← map_add]; rfl
      algebraMap_mem' := fun c => by
        have hcc : h (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω c) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω c := by
          rw [IsScalarTower.algebraMap_apply (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) k Ω, AlgEquiv.commutes]
        have hc' : h (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω c) ∈ S := by rw [hcc]; exact Subalgebra.algebraMap_mem _ c
        refine ⟨Subalgebra.algebraMap_mem _ c, hc', ?_⟩
        have l1 : (⟨h (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω c), hc'⟩ : S) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S c := Subtype.ext hcc
        have l2 : (⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω c, Subalgebra.algebraMap_mem _ c⟩ : S₀) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S₀ c := rfl
        rw [l1, l2, AlgHom.commutes, AlgHom.commutes, hcc] }
  have genC : ∀ f ∈ X.C₁.R, f ∈ M := by
    intro f hf
    have hf₀ : f ∈ S₀ := hRS₀ (hC1 f hf)
    have hgm : (if bb then (FF t).g else (FF t).g.symm) f ∈ localHenselization (normValuation Ω) (productChartRing X.C₂ a) := by
      cases bb
      · exact (X.g_mem t f hf).2
      · exact (X.g_mem t f hf).1
    have hf2 : h f ∈ S₂ := by rw [← SetLike.mem_coe, hS₂', hh f hf]; exact hgm
    refine ⟨hf₀, hS₂S hf2, ?_⟩
    have hRa1 : f ∈ productChartRing X.C₁ a := le_centerSubalgebra _ _ ((le_sup_left : X.C₁.R ≤ _) hf)
    let π₂ : S₂ →ₐ[(Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))] Ω := π.comp (Subalgebra.inclusion hS₂S)
    have hπ₂ : IsCentredPoint S₂ X.C₂.x π₂ := by
      refine ⟨fun z => ⟨?_, fun hz => ?_⟩, fun i z hz => ?_⟩
      · exact norm_le_one_of_normValuation_le_one (normValuation_map_le_one_of_isInUnitBall hπ (Subalgebra.inclusion hS₂S z) (hS1 _ (hS₂S z.2)))
      · exact norm_lt_one_of_normValuation_lt_one (valuation_apply_lt_one_of_isInUnitBall hπ (Subalgebra.inclusion hS₂S z) (by
          have h' : ‖(z : Ω)‖₊ < 1 := by exact_mod_cast hz
          exact h'))
      · have hx0 : X.C₂.x i ∈ S₀ := hRS₀ (hC2 (X.C₂.x_mem i).1)
        have := normValuation_map_of_isMonomial R₀ S₀ hRS₀ π₀ hπ₀ ⟨X.C₂.x i, hx0⟩ (hMo i)
        refine (congrArg (fun y => ‖π y‖) (Subtype.ext hz : Subalgebra.inclusion hS₂S z = ⟨X.C₂.x i, hS₀S hx0⟩)).trans ?_
        exact norm_eq_of_normValuation_eq this
    have hP1eq : π₂.comp (Subalgebra.inclusion hRa2) = P.1 := AlgHom.ext fun x => rfl
    have key := X.mφ_eq S₂ hRa2 hS₂' π₂ hπ₂ bb t ⟨f, hRa1⟩ ⟨h f, hf2⟩ (hh f hf)
    rw [hP1eq] at key
    calc π ⟨h f, hS₂S hf2⟩ = π₂ ⟨h f, hf2⟩ := rfl
      _ = (familyPoint Z bb t P).1 ⟨f, hRa1⟩ := key.symm
      _ = h (P''.1 ⟨f, hRa1⟩) := e1 _
      _ = h (π'' ⟨f, hf₀⟩) := by rw [h1 ⟨f, hRa1⟩ ⟨f, hf₀⟩ rfl]
  have genV : ∀ i, BallDynamics.allVars Z i ∈ M := by
    intro i
    have hf' : h (BallDynamics.allVars Z i) ∈ S := by rw [hfix]; exact hVS i
    refine ⟨hV i, hf', ?_⟩
    calc π ⟨h (BallDynamics.allVars Z i), hf'⟩ = π ⟨BallDynamics.allVars Z i, hVS i⟩ := by congr 1; exact Subtype.ext (hfix i)
      _ = (familyPoint Z bb t P).2 i := rfl
      _ = h (P''.2 i) := e2 i
      _ = h (π'' ⟨BallDynamics.allVars Z i, hV i⟩) := by rw [h2 i ⟨BallDynamics.allVars Z i, hV i⟩ rfl]
  have hAM : A₀ ≤ M := hA₀.trans (sup_le (fun f hf => genC f hf)
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact genV i)))
  intro f hf f' f₀ hf' hf₀
  obtain ⟨h0, h1', eq⟩ := hAM hf
  have q1 : f' = ⟨h f, h1'⟩ := Subtype.ext hf'
  have q2 : f₀ = ⟨f, h0⟩ := Subtype.ext hf₀
  rw [q1, q2, eq, hi]

end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
