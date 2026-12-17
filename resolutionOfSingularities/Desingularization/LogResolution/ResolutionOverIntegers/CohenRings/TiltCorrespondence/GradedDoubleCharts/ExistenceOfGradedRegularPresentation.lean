import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RegularRingOfSncChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedRegularPresentation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  MvPolynomial
universe u

theorem existsGradedRegularPresentation {p : ℕ} [Fact p.Prime] (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u}
    [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : ExistsGradedRegularPresentation Λ hB := by
  intro K₂ _ _ _ jj r F₂ AA₀ α X hch hXsp hα hsnc hpull hXp hXw hpF hsc1
  have hinv : F₂.G.IsHomogeneous AA₀ := WeightedHomogeneousPresentation.isHomogeneous_of_cover F₂.G AA₀ fun R hR => by
    obtain ⟨A, hA, hAi, hRA, hAX⟩ := F₂.inv R (hXsp ▸ hR)
    exact ⟨A, hA, hAi, hRA, hXsp ▸ hAX⟩
  have hp0 : (F₂.p : K₂) ≠ 0 := by
    intro h0
    apply WeightedHomogeneousPresentation.natCast_ne_zero_of_maximalIdeal_eq_span_insert p t hB.maxl hB.dim
    apply FaithfulSMul.algebraMap_injective Λ K₂
    rw [map_zero, map_natCast, ← hpF]; exact h0
  have hpR : ∀ R ∈ spec AA₀, (F₂.p : K₂) ∈ spanIn R {∏ i, (X i : K₂) ^ α i} := fun R hR => by
    rw [← hpull R (hXsp ▸ hR)]
    exact Submodule.subset_span ⟨R, hXsp ▸ hR, NormalAffineChart.dominates_refl R, F₂.pπ R (hXsp ▸ hR)⟩
  have htR : ∀ l, ∀ R ∈ spec AA₀, algebraMap Λ K₂ (t l) ∈ spanIn R {∏ i, (X i : K₂) ^ α i} :=
    fun l R hR => by
      rw [← hpull R (hXsp ▸ hR)]
      exact Submodule.subset_span ⟨R, hXsp ▸ hR, NormalAffineChart.dominates_refl R, hsc1 R (hXsp ▸ hR) l⟩
  have hX0 : (∏ i, (X i : K₂) ^ α i) ≠ 0 := by
    intro h0
    have hR₀ : localizationAt AA₀ ⊥ ∈ spec AA₀ := ⟨⊥, Ideal.isPrime_bot, rfl⟩
    have := hpR _ hR₀
    rw [h0] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact hp0 (by rw [← hc, smul_zero])
  have hXpc : (∏ i, (X i : K₂) ^ α i) ∈ F₂.G.pc (∑ i, α i • torusWeight jj r i) :=
    HomogeneousGenerators.prod_mem_piece F₂.G Finset.univ (fun i => (X i : K₂) ^ α i) (fun i => α i • torusWeight jj r i)
      fun i _ => HomogeneousGenerators.pow_mem_piece F₂.G (hXw i) (α i)
  have hdiv : ∀ c : Λ, algebraMap Λ K₂ c / ∏ i, (X i : K₂) ^ α i ∈
      F₂.G.pc (-(∑ i, α i • torusWeight jj r i)) := by
    intro c
    have := F₂.G.mul _ _ _ _ (SymmetricAlgebraGrading.algebraMap_mem_piece_zero F₂.G c) (F₂.G.inv _ _ hXpc)
    rw [zero_add, ← div_eq_mul_inv] at this
    exact this
  have hgA : (F₂.p : K₂) / ∏ i, (X i : K₂) ^ α i ∈ AA₀ := WeightedHomogeneousPresentation.div_mem_of_mem_spanIn AA₀ hX0 hpR
  have hhA : ∀ l, algebraMap Λ K₂ (t l) / ∏ i, (X i : K₂) ^ α i ∈ AA₀ :=
    fun l => WeightedHomogeneousPresentation.div_mem_of_mem_spanIn AA₀ hX0 (htR l)
  let gfam : Fin (1 + m) → AA₀ := Fin.append ![⟨_, hgA⟩] fun l => ⟨_, hhA l⟩
  have hg : ∀ j, (gfam j : K₂) ∈ F₂.G.pc ((fun _ => -(∑ i, α i • torusWeight jj r i)) j) := by
    intro j
    refine Fin.addCases (fun j0 => ?_) (fun l => ?_) j
    · have : j0 = 0 := Subsingleton.elim _ _
      subst this
      have := hdiv (F₂.p : Λ)
      simpa [gfam, Fin.append_left] using this
    · simpa [gfam, Fin.append_right] using hdiv (t l)
  obtain ⟨N₀, w₀, ψ₀, yv, G₀, hs, hψX, hwX, hw, hker, hG₀, hyv, hwy, hψy⟩ :=
    WeightedHomogeneousPresentation.exists_weightedHomogeneous_presentation F₂.G AA₀ hinv hch.1 X (torusWeight jj r) hXw gfam _ hg
  have hXψ : ((ψ₀ (monomialX α) : AA₀) : K₂) = ∏ i, (X i : K₂) ^ α i := by
    simp [monomialX, map_prod, map_pow, hψX]
  have hreg : IsRegularRing AA₀ :=
    isRegularRingOfSncChart Λ K₂ AA₀ (pullback F₂.X F₂.π) hch fun R hR => hsnc R (hXsp ▸ hR)
  let eQ : (PresentationRing Λ r N₀ ⧸ RingHom.ker ψ₀.toRingHom) ≃+* AA₀ :=
    (Ideal.quotientKerAlgEquivOfSurjective hs).toRingEquiv
  have hy0 : ((ψ₀ (MvPolynomial.X (Sum.inr (yv (Fin.castAdd m 0)))) : AA₀) : K₂) =
      (F₂.p : K₂) / ∏ i, (X i : K₂) ^ α i := by
    rw [hψy]; simp [gfam, Fin.append_left]
  have hyl : ∀ l, ((ψ₀ (MvPolynomial.X (Sum.inr (yv (Fin.natAdd 1 l)))) : AA₀) : K₂) =
      algebraMap Λ K₂ (t l) / ∏ i, (X i : K₂) ^ α i := by
    intro l; rw [hψy]; simp [gfam, Fin.append_right]
  refine ⟨N₀, w₀, ψ₀, yv (Fin.castAdd m 0), fun l => yv (Fin.natAdd 1 l), G₀, hs, hψX, hwX, hw, hker, hG₀,
    fun l l' h => Fin.natAdd_injective m 1 (hyv h), fun l h => ?_, hwy _, ?_, fun l => ⟨hwy _, ?_⟩,
    IsRegularRing.of_ringEquiv eQ.symm, ?_⟩
  · have := hyv h
    rw [Fin.ext_iff] at this
    simp at this
  · apply Subtype.ext
    rw [map_sub, map_mul, Subalgebra.coe_sub, Subalgebra.coe_mul, hXψ, hy0, map_natCast]
    simp only [SubringClass.coe_natCast]
    rw [hpF]
    field_simp
    simp
  · apply Subtype.ext
    rw [map_sub, map_mul, Subalgebra.coe_sub, Subalgebra.coe_mul, hXψ, hyl l, MvPolynomial.algHom_C]
    simp only [Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero]
    field_simp
    simp
  · intro hm
    have : ψ₀ (monomialX α) = 0 := hm
    exact hX0 (by rw [← hXψ, this]; rfl)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
