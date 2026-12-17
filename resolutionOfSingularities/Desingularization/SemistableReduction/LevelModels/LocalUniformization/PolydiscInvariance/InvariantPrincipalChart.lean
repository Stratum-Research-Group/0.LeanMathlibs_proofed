import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CubeChartOfGenerator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem le_of_mem_spec (L : AlgebraicLemmas vk) {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R :=
  ((L.base.spec_iff.1 h).2).1

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isHomogeneous_mul {j : ℕ} {G : TorusGrading vk K j} {a b : K} (ha : CommutativeAlgebra.IsHomogeneous G a) (hb : CommutativeAlgebra.IsHomogeneous G b) :
    CommutativeAlgebra.IsHomogeneous G (a * b) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨l', hl'⟩ := hb
  exact ⟨l + l', G.mul l l' a b hl hl'⟩

theorem isHomogeneous_one {j : ℕ} (G : TorusGrading vk K j) : CommutativeAlgebra.IsHomogeneous G (1 : K) := ⟨0, G.one⟩

theorem isHomogeneous_inv {j : ℕ} {G : TorusGrading vk K j} {a : K} (ha : CommutativeAlgebra.IsHomogeneous G a) : CommutativeAlgebra.IsHomogeneous G a⁻¹ := by
  obtain ⟨l, hl⟩ := ha
  exact ⟨-l, G.inv l a hl⟩
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

structure IsInvariantPrincipalChart (A : LocalizedFrame vk) (baseChart : Subalgebra vk.integer A.K) (g : A.K) : Prop where
  chart : GlobalPrincipalization.IsAffineChart baseChart
  sub : spec baseChart ⊆ A.variety
  inv : A.F.G.IsHomogeneousSubalgebra baseChart
  gmem : g ∈ baseChart
  g0 : g ≠ 0
  hom : CommutativeAlgebra.IsHomogeneous A.F.G g
  pi : ∀ R ∈ spec baseChart, A.F.π R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g}

theorem exists_isInvariantPrincipalChart_mem_spec (L : AlgebraicLemmas vk) (A : LocalizedFrame vk) {R : Subalgebra vk.integer A.K} (hR : R ∈ A.variety) :
    ∃ baseChart g, IsInvariantPrincipalChart A baseChart g ∧ R ∈ spec baseChart := by
  classical
  obtain ⟨A1, hA1c, hA1i, hRA1, hA1X⟩ := A.F.inv R hR
  obtain ⟨S, hSf, ⟨hSA, hSgen⟩, hShom, hSnz, ⟨s0, hs0⟩⟩ :=
    L.idls.inv_fin A.F.idl A.F.πinv hA1c hA1i hA1X
  have hRl : CommutativeAlgebra.IsLocalSubalgebra R := (L.base.spec_iff.1 hRA1).1
  obtain ⟨g0, hg0⟩ := A.pp R hR
  have eR : A.F.π R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := hSgen R hRA1
  have hg00 : g0 ≠ 0 := by
    rintro rfl
    have : s0 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R ({0} : Set A.K) := by rw [← hg0, eR]; exact mem_span_of_mem hs0
    obtain ⟨r, -, e⟩ := mem_span_singleton_iff_exists_eq_mul.1 this
    exact hSnz s0 hs0 (by rw [e, mul_zero])
  obtain ⟨t, htS, ht0, et⟩ := L.base.gen_of_princ hRl hg00 (eR.symm.trans hg0)
  have hden : ∀ s ∈ S, ∃ h ∈ A1, CommutativeAlgebra.IsHomogeneous A.F.G h ∧ IsUnitIn R h ∧ h * s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A1 {t} := by
    intro s hs
    have hsR : s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {t} := by rw [← et]; exact mem_span_of_mem hs
    exact L.grad.denom hA1i hRA1 (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hShom t htS)
      (hShom s hs) hsR
  choose! hf hfA hfH hfU hfs using hden
  set T := hSf.toFinset
  set H := ∏ s ∈ T, hf s
  have hHA : H ∈ A1 :=
    Subalgebra.prod_mem _ (fun s hs => hfA s ((Set.Finite.mem_toFinset hSf).1 hs))
  have hHH : CommutativeAlgebra.IsHomogeneous A.F.G H := Finset.prod_induction _ _ (fun _ _ => isHomogeneous_mul) (isHomogeneous_one _)
    (fun s hs => hfH s ((Set.Finite.mem_toFinset hSf).1 hs))
  have hHU : IsUnitIn R H := Finset.prod_induction _ _ (fun _ _ => isUnitIn_mul) (isUnitIn_one R)
    (fun s hs => hfU s ((Set.Finite.mem_toFinset hSf).1 hs))
  obtain ⟨hA0c, hA0s⟩ := L.base.away_chart hA1c hHA hHU.2.1
  refine ⟨CommutativeAlgebra.away A1 H, t, ⟨hA0c, ?_, ?_, ?_, ht0, hShom t htS, ?_⟩, ?_⟩
  · rw [hA0s]; exact fun R' hR' => hA1X hR'.1
  · exact L.grad.adjoin hA1i (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact isHomogeneous_inv hHH)
  · exact Algebra.subset_adjoin (Or.inl (hSA htS))
  · intro R' hR'
    rw [hA0s] at hR'
    obtain ⟨hR'1, hR'H⟩ := hR'
    have hle := le_of_mem_spec L hR'1
    rw [hSgen R' hR'1]
    apply Set.Subset.antisymm
    · apply span_subset_span_of_subset
      intro s hs
      have hsT : s ∈ T := (Set.Finite.mem_toFinset hSf).2 hs
      have hH : H = hf s * ∏ x ∈ T.erase s, hf x := (Finset.mul_prod_erase T hf hsT).symm
      have hs0 : hf s ≠ 0 := fun h0 => hR'H.2.1 (by rw [hH, h0, zero_mul])
      have hp0 : (∏ x ∈ T.erase s, hf x) ≠ 0 := fun h0 => hR'H.2.1 (by rw [hH, h0, mul_zero])
      have hU : IsUnitIn R' (hf s) := by
        refine ⟨hle (hfA s hs), hs0, ?_⟩
        have e : (hf s)⁻¹ = (∏ x ∈ T.erase s, hf x) * H⁻¹ := by
          rw [hH, mul_inv, mul_comm (hf s)⁻¹, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
        rw [e]
        exact R'.mul_mem (hle (Subalgebra.prod_mem _ (fun x hx => hfA x
          ((Set.Finite.mem_toFinset hSf).1 (Finset.mem_of_mem_erase hx))))) hR'H.2.2
      obtain ⟨r, hr, e⟩ := mem_span_singleton_iff_exists_eq_mul.1 (span_subset_span_of_le hle (hfs s hs))
      refine mem_span_singleton_iff_exists_eq_mul.2 ⟨(hf s)⁻¹ * r, R'.mul_mem hU.2.2 hr, ?_⟩
      rw [mul_assoc, ← e, ← mul_assoc, inv_mul_cancel₀ hU.2.1, one_mul]
    · exact span_mono (Set.singleton_subset_iff.2 htS)
  · rw [hA0s]; exact ⟨hRA1, hHU⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
