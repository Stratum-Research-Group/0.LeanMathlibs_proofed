import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.EtaleChartsNearBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.WeightedHomogeneousPieces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousParts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.WeightedHomogeneousPresentation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {n : ℕ}

theorem isHomogeneous_of_cover (G : TorusGrading Λ K n) (A₀ : Subalgebra Λ K)
    (hX : ∀ R ∈ spec A₀, ∃ A, IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ spec A₀) : G.IsHomogeneous A₀ := by
  intro x hx
  have hle : ∀ A : Subalgebra Λ K, spec A ⊆ spec A₀ → A₀ ≤ A := fun A hA y hy =>
    NormalAffineChart.mem_iff_forall_mem_spec.2 fun R hR => NormalAffineChart.le_of_mem_spec (hA hR) hy
  have hR₀ : localizationAt A₀ ⊥ ∈ spec A₀ := ⟨⊥, Ideal.isPrime_bot, rfl⟩
  obtain ⟨A', -, hA'inv, -, hA'sub⟩ := hX _ hR₀
  obtain ⟨s, c, hc, -, hsum⟩ := GradingProperties.exists_sum_piece_of_mem_homogeneousPart G (hA'inv (hle A' hA'sub hx))
  have key : ∀ l ∈ s, c l ∈ A₀ := by
    intro l hl
    rw [NormalAffineChart.mem_iff_forall_mem_spec]
    intro R hR
    obtain ⟨A, -, hAinv, hRA, hAsub⟩ := hX R hR
    have := GradingProperties.piece_mem_of_sum_mem_of_le_homogeneousPart G (N := Subalgebra.toSubmodule A) hAinv s c (fun l => (hc l).1)
      (by rw [← hsum]; exact hle A hAsub hx) l hl
    exact NormalAffineChart.le_of_mem_spec hRA this
  rw [hsum]
  exact Submodule.sum_mem _ fun l hl => GradingProperties.mem_homogeneousPart_of_mem_piece G (hc l).1 (key l hl)

theorem div_mem_of_mem_spanIn (A₀ : Subalgebra Λ K) {x y : K} (hy : y ≠ 0) (h : ∀ R ∈ spec A₀, x ∈ spanIn R {y}) :
    x / y ∈ A₀ := by
  rw [NormalAffineChart.mem_iff_forall_mem_spec]
  intro R hR
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h R hR)
  rw [← hc, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self hy, mul_one]
  exact c.2

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {n : ℕ}

theorem weightedHomogeneousComponent_mem_ker {σ : Type*} (G : TorusGrading Λ K n) {A : Subalgebra Λ K} (ψ : MvPolynomial σ Λ →ₐ[Λ] A)
    (w : σ → Fin n → ℤ) (hw : ∀ v, ((ψ (X v) : A) : K) ∈ G.pc (w v)) {f : MvPolynomial σ Λ} (hf : ψ f = 0)
    (m : Fin n → ℤ) : ψ (weightedHomogeneousComponent w m f) = 0 := by
  classical
  obtain ⟨s, hms, hP⟩ := SymmetricAlgebraGrading.exists_eq_weightedHomogeneousComponent_add_sum w f m
  have h0 : ((ψ f : A) : K) = ψ (weightedHomogeneousComponent w m f) +
      ∑ k ∈ s, ((ψ (weightedHomogeneousComponent w k f) : A) : K) := by
    conv_lhs => rw [hP]
    simp
  rw [hf] at h0
  have h1 : ((ψ (weightedHomogeneousComponent w m f) : A) : K) =
      -∑ k ∈ s, ((ψ (weightedHomogeneousComponent w k f) : A) : K) := by
    rw [eq_neg_iff_add_eq_zero, ← h0]; rfl
  have hz := SymmetricAlgebraGrading.eq_zero_of_mem_piece_of_mem_iSup_ne G
    (SymmetricAlgebraGrading.mem_piece_of_isWeightedHomogeneous G ψ w hw (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
    (h1 ▸ Submodule.neg_mem _ (SymmetricAlgebraGrading.sum_mem_iSup_piece_ne G s _ id m
      (fun k _ => SymmetricAlgebraGrading.mem_piece_of_isWeightedHomogeneous G ψ w hw (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
      (fun k hk h => hms (h ▸ hk))))
  exact Subtype.ext hz

theorem exists_finset_weightedHomogeneous_span_ker {σ : Type*} [Finite σ] [IsNoetherianRing Λ] (G : TorusGrading Λ K n) {A : Subalgebra Λ K}
    (ψ : MvPolynomial σ Λ →ₐ[Λ] A) (w : σ → Fin n → ℤ) (hw : ∀ v, ((ψ (X v) : A) : K) ∈ G.pc (w v)) :
    ∃ G₀ : Finset (MvPolynomial σ Λ), RingHom.ker ψ.toRingHom = Ideal.span (G₀ : Set (MvPolynomial σ Λ)) ∧
      ∀ g ∈ G₀, ∃ e, IsWeightedHomogeneous w g e := by
  classical
  set H : Set (MvPolynomial σ Λ) := {f | ψ f = 0 ∧ ∃ e, IsWeightedHomogeneous w f e} with hH
  have hspan : RingHom.ker ψ.toRingHom = Ideal.span H := by
    apply le_antisymm
    · intro f hf
      have hf' : ψ f = 0 := hf
      obtain ⟨s, -, hP⟩ := SymmetricAlgebraGrading.exists_eq_weightedHomogeneousComponent_add_sum w f 0
      rw [hP]
      refine Ideal.add_mem _ (Ideal.subset_span ⟨weightedHomogeneousComponent_mem_ker G ψ w hw hf' 0,
        0, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩) (Ideal.sum_mem _ fun k _ => ?_)
      exact Ideal.subset_span ⟨weightedHomogeneousComponent_mem_ker G ψ w hw hf' k, k,
        weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
    · rw [Ideal.span_le]
      intro f hf
      exact hf.1
  obtain ⟨S', hS'⟩ := (IsNoetherian.noetherian (RingHom.ker ψ.toRingHom) :
    (RingHom.ker ψ.toRingHom).FG)
  have hmem : ∀ s ∈ S', s ∈ Submodule.span (MvPolynomial σ Λ) H := by
    intro s hs
    have : s ∈ RingHom.ker ψ.toRingHom := hS' ▸ Submodule.subset_span hs
    rw [hspan] at this
    exact this
  choose T hTH hsT using fun (s : S') => Submodule.mem_span_finite_of_mem_span (hmem s.1 s.2)
  refine ⟨S'.attach.biUnion T, ?_, ?_⟩
  · apply le_antisymm
    · rw [← hS', Submodule.span_le]
      intro s hs
      exact Submodule.span_mono (fun x hx => Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨⟨s, hs⟩, Finset.mem_attach _ _, hx⟩)) (hsT ⟨s, hs⟩)
    · rw [hspan]
      apply Ideal.span_mono
      intro x hx
      obtain ⟨s, -, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
      exact hTH s hx
  · intro x hx
    obtain ⟨s, -, hx⟩ := Finset.mem_biUnion.1 hx
    exact (hTH s hx).2

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.WeightedHomogeneousPresentation
