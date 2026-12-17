import Foliation.AllRanks.Local.Uniformization.NormalisationLocalisation
import Foliation.AllRanks.Local.Assembly.NormalisationLocalRingsConjugate

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem subalgebra_map_eq_of_mem_iff_symm (K : IntermediateField k E) (τ : E ≃ₐ[K] E) (S T : Subalgebra k E)
    (h : ∀ z, z ∈ T ↔ τ.symm z ∈ S) : S.map ((τ : E →ₐ[K] E).restrictScalars k) = T := by
  ext z
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply (h _).2
    show τ.symm (τ w) ∈ S
    rw [AlgEquiv.symm_apply_apply]; exact hw
  · intro hz
    refine ⟨τ.symm z, (h z).1 hz, ?_⟩
    show τ (τ.symm z) = z
    exact AlgEquiv.apply_symm_apply τ z

theorem exists_conj_locAt_of_comap_eq (K : IntermediateField k E) [CharZero k] [IsAlgClosed E] [Algebra.IsAlgebraic K E]
    (A : Subalgebra k E) (hAK : ∀ z ∈ A, z ∈ K) (hfg : A.FG) (hic : IsIntegrallyClosed A)
    (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {r m : ℕ} (hm : 0 < m) (G n : Fin r → E)
    (hG : ∀ i, G i ∈ A) (hn : ∀ i, n i ^ m = G i) (P₁ P₂ : Ideal (kummerNormalization K A n m)) (hP₁ : P₁.IsPrime)
    (hP₂ : P₂.IsPrime)
    (hunder : ∀ a : A, (⟨a, Local.Uniformization.le_onor K A hAK n m a.2⟩ : kummerNormalization K A n m) ∈ P₁ ↔
      (⟨a, Local.Uniformization.le_onor K A hAK n m a.2⟩ : kummerNormalization K A n m) ∈ P₂) :
    ∃ τ : E ≃ₐ[K] E, (localizationAt (kummerNormalization K A n m) P₁).map ((τ : E →ₐ[K] E).restrictScalars k) =
      localizationAt (kummerNormalization K A n m) P₂ := by
  classical
  let p : Ideal A := P₁.comap (Subalgebra.inclusion (Local.Uniformization.le_onor K A hAK n m))
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have h1 : ∀ a : A, (⟨a, Local.Uniformization.le_onor K A hAK n m a.2⟩ : kummerNormalization K A n m) ∈ P₁ ↔ a ∈ p := fun a => Iff.rfl
  have h2 : ∀ a : A, (⟨a, Local.Uniformization.le_onor K A hAK n m a.2⟩ : kummerNormalization K A n m) ∈ P₂ ↔ a ∈ p :=
    fun a => (hunder a).symm.trans (h1 a)
  obtain ⟨M₁, hM₁, e₁⟩ := Local.Uniformization.exists_maximal_onor_locAt_of_prime K A hAK p hp n m P₁ hP₁ h1
  obtain ⟨M₂, hM₂, e₂⟩ := Local.Uniformization.exists_maximal_onor_locAt_of_prime K A hAK p hp n m P₂ hP₂ h2
  haveI := Local.Slicing.isLocalRing_localizationAt A p hp
  haveI := Local.Slicing.isNoetherianRing_localizationAt A p hp hfg
  haveI := Local.Slicing.isIntegrallyClosed_localizationAt A p hp hic
  have hOK := Local.Uniformization.locAt_subset_field K A hAK p
  have hfracO : ∀ x ∈ K, ∃ a ∈ localizationAt A p, ∃ b ∈ localizationAt A p, b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x hx
    exact ⟨a, Local.Slicing.le_localizationAt A p hp ha, b, Local.Slicing.le_localizationAt A p hp hb, hb0, rfl⟩
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : NeZero (m : E) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic m E)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos m E hm))
  have hζ : IsPrimitiveRoot ζ m := (Polynomial.isRoot_cyclotomic_iff).1 hζr
  obtain ⟨τ, hτ⟩ := Local.Assembly.locAt_onor_conjugate_of_maximal K (localizationAt A p) hOK hfracO hm hζ G n
    (fun i => Local.Slicing.le_localizationAt A p hp (hG i)) hn M₁ M₂ hM₁ hM₂
  exact ⟨τ, by rw [← e₁, ← e₂]; exact subalgebra_map_eq_of_mem_iff_symm K τ _ _ hτ⟩

end Foliation.AllRanks.Global.EtaleSpreading
