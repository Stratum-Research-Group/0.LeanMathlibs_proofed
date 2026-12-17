import Desingularization.SemistableReduction.StableCharts.NearnessOfNormBound
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem isGroupLaw_of_isCompatibleFamily [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1)
    (hP1 : ExistsProductChart k Ω) (hLH : PointsExtendToHenselization k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω))
    (hEps : Desingularization.SemistableReduction.Charts.ExpNegEpsMonotoneTendstoOne k Ω (normValuation Ω)) (hCor : Desingularization.SemistableReduction.Charts.ExistsLiftOfNearPoint k Ω (normValuation Ω))
    (hJ : JacobianBoundAt p K a FF ℓA) (hBQ : BallLemmaAcrossValuationsAt p K a FF ℓA)
    (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hE₁ : HasLocalMonomialization (normValuation Ω) Y.Q.fieldRange) (hF₁ : IsFullValuation (normValuation Ω) Y.Q.fieldRange) (hcap : IsGroupLawCompatible X)
    (t : Fin n) (Φ₁ : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c)) (hC : IsCompatibleFamily Y t Φ₁) : Φ₁.IsGroupLaw := by
  obtain ⟨c, a'₀, a''₀, P₁, P₂, P₃, C, j', j'', jm, ϖ, hcR, hgs, -, hCC2, hiso, hfix, hj'', hja, hQ0, hgC1,
    hgC, -, hϖ, hϖθ, hlt, hcoord⟩ := hcap t
  refine ⟨Fin.append (fun i => imageInFieldRange Y (c i)) 0, fun i => ?_, fun a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (norm_restrictQ_of_mem_thirdChart Y hY (c i) (MonomialElements.firstChart_localRing_le_thirdChart_localRing X (hcR i))).1
    | right i =>
      rw [Fin.append_right]; simp
  obtain ⟨S', Pt, hS', hPt, hPtK, hid⟩ := exists_isCentredPoint_eq_of_moves hP1 hLH hLF Y hY hga hg1 hC c a'₀ a''₀ P₁ P₂ P₃ C j' j'' jm
    hcR hgs hCC2 hiso hfix hj'' hja hQ0 hgC1 hgC a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3
  obtain ⟨j₁, hj₁i, hj₁K, -, hQ₁⟩ := h1
  obtain ⟨j₂, hj₂i, hj₂K, -, hQ₂⟩ := h2
  obtain ⟨j₃, hj₃i, hj₃K, -, hQ₃⟩ := h3
  have hQ₁' : ∀ f, Q₁ f = j₁ (Φ₁.g f) := fun f => by rw [hQ₁ f]; simp
  have hQ₂' : ∀ f, Q₂ f = j₂ (Φ₁.g f) := fun f => by rw [hQ₂ f]; simp
  have hQ₃' : ∀ f, Q₃ f = j₃ (Φ₁.g f) := fun f => by rw [hQ₃ f]; simp
  have h₂ : ∀ z, ‖Q₂ z‖ = ‖(z : Ω)‖ := fun z => by rw [hQ₂', hj₂i, Φ₁.iso]
  have hu₂ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₂ z = Y.u := fun z hz => by
    rw [hQ₂', hz, hC.1, ← hz, hj₂K z, hQ₁', hz, hC.1, ← hz, hj₁K z]; rfl
  have hu₃ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₃ z = Y.u := fun z hz => by
    rw [hQ₃', hz, hC.1, ← hz, hj₃K z]; rfl
  have hlt' : ∀ x : K, (x : Ω) ∈ X.C₁.R → ‖Q₃ (imageInFieldRange Y x) - Q₂ (imageInFieldRange Y x)‖ < 1 := by
    intro x hx
    obtain ⟨y₂, y₃, hy₂, hy₃, e₂, e₃⟩ := hid x hx
    rw [e₂, e₃, norm_sub_rev, ← map_sub]
    refine (hPt.1 _).2 ?_
    rw [Subalgebra.coe_sub, hy₂, hy₃]; exact hlt x hx
  have hco' : ∀ i (x ν : K), (x : Ω) = X.C₁.coordinates i → (ν : Ω) = X.C₁.logNormalizer i →
      ‖Q₃ (imageInFieldRange Y x) - Q₂ (imageInFieldRange Y x)‖ ≤ X.θ * ‖restrictQ Y ν‖ := by
    intro i x ν hx hν
    have hxR : (x : Ω) ∈ X.C₁.R := by rw [hx]; exact coordinates_mem_localRing X.C₁ i
    obtain ⟨y₂, y₃, hy₂, hy₃, e₂, e₃⟩ := hid x hxR
    have hD : ((y₂ - y₃ : S') : Ω) / (ϖ * X.C₁.logNormalizer i) ∈ localHenselization (normValuation Ω) (productChartRing X.C₂ (Fin.append a'₀ a''₀)) := by
      rw [Subalgebra.coe_sub, hy₂, hy₃]; exact hcoord i x hx
    have := norm_isCentredPoint_le_monomialNormBound Y hY S' Pt hS' hPt hPtK ϖ hϖ hϖθ i ν hν (y₂ - y₃) hD
    rw [e₂, e₃, norm_sub_rev, ← map_sub]; exact this
  exact isNear_of_norm_sub_le hw hEps hCor hJ hBQ Y hY hE₁ hF₁ Q₂ Q₃ h₂ hu₂ hu₃ hlt' hco'

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
