import Desingularization.SemistableReduction.PthRootSeries.InitialCoordsPBasis
import Desingularization.ReductionOrder.TaylorExpansion
import Desingularization.SemistableReduction.TaylorPolydiscs.DerivativeDefect
import Desingularization.SemistableReduction.PthRootSeries.BaseEmbedding
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseExpansion
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.NilpotentDerivations.TaylorFlow

section
variable {n : ℕ} {R : Type u} [NormedField R]

noncomputable def hasseExpansion : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R →+* MvPowerSeries (Fin n) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) :=
  (Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv (σ := Fin n) (τ := Fin n) (R := R)).toRingHom.comp (Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Fin n) (R := R)).toRingHom

lemma coeff_hasseExpansion (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) (I : Fin n →₀ ℕ) : coeff I (hasseExpansion f) = hasseDeriv I f := by
  ext J
  show coeff J (coeff I (Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv (Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion f))) = _
  rw [Desingularization.NilpotentDerivations.TaylorFlow.coeff_coeff_curryRingEquiv, Desingularization.NilpotentDerivations.TaylorFlow.coeff_taylorExpansion]
  rfl

lemma hasseDeriv_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) : hasseDeriv 0 f = f := by
  ext J
  show (∏ s, ((J s + (0 : Fin n →₀ ℕ) s).choose ((0 : Fin n →₀ ℕ) s) : R)) * coeff (J + 0) f = coeff J f
  simp

lemma hasseExpansion_X (i : Fin n) : hasseExpansion (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) = C (X i) + X i := by
  classical
  ext I J
  show coeff J (coeff I (Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv (Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R)))) = _
  rw [Desingularization.NilpotentDerivations.TaylorFlow.coeff_coeff_curryRingEquiv, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion_X, map_add, map_add, map_add, coeff_X, coeff_X, coeff_C, coeff_X,
    Desingularization.NilpotentDerivations.TaylorFlow.single_inl_eq_sumExponentEquiv_symm, Desingularization.NilpotentDerivations.TaylorFlow.single_inr_eq_sumExponentEquiv_symm]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  have hs : Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) := Finsupp.single_ne_zero.2 one_ne_zero
  by_cases hI : I = 0 <;> by_cases hJ : J = Finsupp.single i 1 <;> by_cases hJ0 : J = 0 <;>
    by_cases hIs : I = Finsupp.single i 1 <;> simp_all [coeff_X, coeff_one, eq_comm]

lemma norm_coeff_hasseDeriv_le [IsUltrametricDist R] (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) (I J : Fin n →₀ ℕ) :
    ‖coeff J (hasseDeriv I f)‖ ≤ ‖coeff (J + I) f‖ := by
  show ‖(∏ s, ((J s + I s).choose (I s) : R)) * coeff (J + I) f‖ ≤ _
  rw [norm_mul, norm_prod]
  refine (mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun s _ => IsUltrametricDist.norm_natCast_le_one R _) (norm_nonneg _)).trans (by rw [one_mul])

lemma isBdd_hasseDeriv [IsUltrametricDist R] {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : Fin n →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I f) := by
  obtain ⟨C', hC⟩ := hf
  exact ⟨C', fun J => (norm_coeff_hasseDeriv_le f I J).trans (hC _)⟩

end
section
variable {n : ℕ} {P₀ P : Type u} [NormedField P₀] [IsUltrametricDist P₀] [NormedField P]

theorem coeff_taylor_eq_hasseDeriv (p : ℕ) [Fact p.Prime] [CharP P₀ p] [PerfectRing P₀ p] [CharP P p]
    (O : Subalgebra P₀ (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀)) (O_eq : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ξ : O →+* P)
    (L : Subfield P) (O_le : ∀ f, ξ f ∈ L) (τ : L →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
    (τ_c : ∀ x, constantCoeff (τ x) = x)
    (τ_X : ∀ (i : Fin n) (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = X i → τ ⟨ξ f, O_le f⟩ = C (ξ f) + X i)
    (f : O) (I : Fin n →₀ ℕ) :
    coeff I (τ ⟨ξ f, O_le f⟩) = ξ ⟨hasseDeriv I f, (O_eq _).2 (isBdd_hasseDeriv ((O_eq _).1 f.2) I)⟩ := by
  classical
  have hmem : ∀ (f : O) I, hasseDeriv I (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) ∈ O :=
    fun f I => (O_eq _).2 (isBdd_hasseDeriv ((O_eq _).1 f.2) I)
  let Ψ : MvPowerSeries (Fin n) O →+* MvPowerSeries (Fin n) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) :=
    MvPowerSeries.map O.val.toRingHom
  have hΨ : Function.Injective Ψ := fun a b h => by
    ext I : 1
    have := congrArg (coeff I) h
    simp only [Ψ, coeff_map] at this
    exact Subtype.ext this
  let e : O → MvPowerSeries (Fin n) O := fun f I => ⟨hasseDeriv I f, hmem f I⟩
  have he : ∀ f, Ψ (e f) = hasseExpansion (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) := fun f => by
    ext I : 1
    rw [coeff_map, coeff_hasseExpansion]; rfl
  let E' : O →+* MvPowerSeries (Fin n) O :=
    { toFun := e
      map_one' := hΨ (by rw [he, map_one, Subalgebra.coe_one, map_one])
      map_mul' := fun a b => hΨ (by rw [map_mul, he, he, he, Subalgebra.coe_mul, map_mul])
      map_zero' := hΨ (by rw [he, map_zero, Subalgebra.coe_zero, map_zero])
      map_add' := fun a b => hΨ (by rw [map_add, he, he, he, Subalgebra.coe_add, map_add]) }
  let G : O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := (MvPowerSeries.map ξ).comp E'
  let F : O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := τ.comp (ξ.codRestrict L O_le)
  let u : Fin n → O := fun i => ⟨X i, (O_eq _).2 ⟨1, fun J => by
    rw [coeff_X]; split_ifs <;> simp⟩⟩
  have hdec : ∀ x : O, ∃ a : (Fin n → Fin p) → O, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p := by
    intro x
    obtain ⟨g, hg, heq⟩ := DerivativeDefect.exists_sum_monomial_mul_pow_char (j := n) (p := p) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) ((O_eq _).1 x.2)
    refine ⟨fun I => ⟨g I, (O_eq _).2 (hg I)⟩, Subtype.ext ?_⟩
    rw [heq]
    push_cast
    rfl
  have hu : ∀ i, F (u i) = G (u i) := by
    intro i
    have h1 : E' (u i) = C (u i) + X i :=
      hΨ (by rw [show E' (u i) = e (u i) from rfl, he, map_add, map_X]; simp [Ψ, u, hasseExpansion_X])
    show τ ⟨ξ (u i), O_le _⟩ = MvPowerSeries.map ξ (E' (u i))
    rw [τ_X i (u i) rfl, h1, map_add, map_C, map_X]
  have hc : ∀ x, constantCoeff (F x) = constantCoeff (G x) := by
    intro x
    show constantCoeff (τ ⟨ξ x, O_le x⟩) = constantCoeff (MvPowerSeries.map ξ (e x))
    rw [τ_c, constantCoeff_map, ← coeff_zero_eq_constantCoeff_apply]
    show ξ x = ξ (⟨hasseDeriv 0 (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀), hmem x 0⟩ : O)
    congr 1
    exact Subtype.ext (hasseDeriv_zero (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀)).symm
  have key := Desingularization.NilpotentDerivations.TaylorFlow.ringHom_ext_of_pBasis (τ := Fin n) (R := P) p u hdec F G hu hc
  exact congrArg (fun Φ => coeff I (Φ f)) key

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseExpansion
