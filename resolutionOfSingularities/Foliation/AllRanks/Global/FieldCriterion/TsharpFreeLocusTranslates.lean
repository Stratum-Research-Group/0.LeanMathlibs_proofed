import Foliation.AllRanks.Global.KummerCharts.KummerGroupConjugatesDerivations
import Foliation.AllRanks.Global.KummerCharts.KummerChartComparison
import Foliation.AllRanks.Global.FieldCriterion.KummerChartGaloisTransitivity

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open KummerCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem kummerAct_kummerAct_inv {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) {y : E} (hy : y ∈ kummerExtension K G m h e) :
    kummerAct σ (kummerAct σ⁻¹ y) = y := by
  rw [← kummerAct_mul σ σ⁻¹ hy, mul_inv_cancel, kummerAct_one]

theorem kummerAct_inv_kummerAct {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) {y : E} (hy : y ∈ kummerExtension K G m h e) :
    kummerAct σ⁻¹ (kummerAct σ y) = y := by
  rw [← kummerAct_mul σ⁻¹ σ hy, inv_mul_cancel, kummerAct_one]

noncomputable def kummerGroupRingEquiv (K : IntermediateField k E) (A : Subalgebra k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) (hAK : ∀ a ∈ A, a ∈ K) (σ : KummerGroup K G m h e) :
    kummerChart K A G m h e ≃+* kummerChart K A G m h e :=
  { toFun := kummerChartAct K A G m h e hAK σ
    invFun := kummerChartAct K A G m h e hAK σ⁻¹
    left_inv := fun x => Subtype.ext (kummerAct_inv_kummerAct σ x.2.2)
    right_inv := fun x => Subtype.ext (kummerAct_kummerAct_inv σ x.2.2)
    map_mul' := map_mul _
    map_add' := map_add _ }

theorem kummerGroupRingEquiv_apply (K : IntermediateField k E) (A : Subalgebra k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) (hAK : ∀ a ∈ A, a ∈ K) (σ : KummerGroup K G m h e) (x : kummerChart K A G m h e) :
    ((kummerGroupRingEquiv K A G m h e hAK σ x : kummerChart K A G m h e) : E) = kummerAct σ (x : E) := rfl

theorem kummerGroupRingEquiv_symm_apply (K : IntermediateField k E) (A : Subalgebra k E) {r' t : ℕ} (G : Fin r' → E)
    (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hAK : ∀ a ∈ A, a ∈ K) (σ : KummerGroup K G m h e)
    (x : kummerChart K A G m h e) :
    (((kummerGroupRingEquiv K A G m h e hAK σ).symm x : kummerChart K A G m h e) : E) = kummerAct σ⁻¹ (x : E) := rfl

section TsharpAct

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (A : Subalgebra k E) (P : Set E)
  {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ)

theorem exists_tsharp_transport (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A)
    (σ : KummerGroup K G m h e) (θ : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e))
    (hθ : θ ∈ InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) :
    ∃ θ' ∈ InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P, ∀ x : kummerChart K A G m h e,
      ((θ' (kummerChartAct K A G m h e hD.mem_functionField σ x) : kummerChart K A G m h e) : E) = kummerAct σ ((θ x : kummerChart K A G m h e) : E) := by
  rw [mem_tsharp_kummerChart_iff K F A P hPA hD.mem_functionField G m h e] at hθ
  obtain ⟨θ', h1, h2, h3⟩ := (kummerGroup_acts_on_kummerChart_ideal_derivations_valuations K F A (InvariantIdeals.boundaryIdeal A P) G m h e hD σ).2.2.1 θ hθ.1 hθ.2
  exact ⟨θ', (mem_tsharp_kummerChart_iff K F A P hPA hD.mem_functionField G m h e θ').2 ⟨h1, h2⟩, fun x => h3 x _ rfl⟩

theorem tsharp_transport_unique (hAK : ∀ a ∈ A, a ∈ K) (σ : KummerGroup K G m h e)
    {θ θ₁ θ₂ : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e)}
    (h₁ : ∀ x, ((θ₁ (kummerChartAct K A G m h e hAK σ x) : kummerChart K A G m h e) : E) =
      kummerAct σ ((θ x : kummerChart K A G m h e) : E))
    (h₂ : ∀ x, ((θ₂ (kummerChartAct K A G m h e hAK σ x) : kummerChart K A G m h e) : E) =
      kummerAct σ ((θ x : kummerChart K A G m h e) : E)) : θ₁ = θ₂ := by
  ext y
  have hy : y = kummerChartAct K A G m h e hAK σ (kummerChartAct K A G m h e hAK σ⁻¹ y) :=
    Subtype.ext (kummerAct_kummerAct_inv σ y.2.2).symm
  rw [hy, h₁, h₂]

variable {K F A P G m h e}

noncomputable def galoisTransport (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A)
    (σ : KummerGroup K G m h e) (θ : InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) :
    InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P :=
  ⟨Classical.choose (exists_tsharp_transport K F A P G m h e hD hPA σ θ.1 θ.2),
    (Classical.choose_spec (exists_tsharp_transport K F A P G m h e hD hPA σ θ.1 θ.2)).1⟩

theorem galoisTransport_spec (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A)
    (σ : KummerGroup K G m h e) (θ : InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) (x : kummerChart K A G m h e) :
    ((((galoisTransport hD hPA σ θ : InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) :
      Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e)) (kummerChartAct K A G m h e hD.mem_functionField σ x) :
        kummerChart K A G m h e) : E) =
      kummerAct σ ((((θ : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e)) x) : kummerChart K A G m h e) : E) :=
  (Classical.choose_spec (exists_tsharp_transport K F A P G m h e hD hPA σ θ.1 θ.2)).2 x

theorem galoisTransport_add (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A)
    (σ : KummerGroup K G m h e) (θ₁ θ₂ : InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) :
    galoisTransport hD hPA σ (θ₁ + θ₂) = galoisTransport hD hPA σ θ₁ + galoisTransport hD hPA σ θ₂ := by
  apply Subtype.ext
  refine tsharp_transport_unique K A G m h e hD.mem_functionField σ (θ := ((θ₁ + θ₂ : InvariantIdeals.foliationLogDerivations K F _ P) :
    Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e))) (galoisTransport_spec hD hPA σ (θ₁ + θ₂)) ?_
  intro x
  have e1 := galoisTransport_spec hD hPA σ θ₁ x
  have e2 := galoisTransport_spec hD hPA σ θ₂ x
  simp only [Submodule.coe_add, Derivation.add_apply, Subalgebra.coe_add] at e1 e2 ⊢
  rw [e1, e2, kummerAct_map_add σ ((θ₁ : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e)) x).2.2 ((θ₂ : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e)) x).2.2]

theorem galoisTransport_smul (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A)
    (σ : KummerGroup K G m h e) (b : kummerChart K A G m h e) (θ : InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) :
    galoisTransport hD hPA σ (b • θ) = kummerGroupRingEquiv K A G m h e hD.mem_functionField σ b • galoisTransport hD hPA σ θ := by
  apply Subtype.ext
  refine (tsharp_transport_unique K A G m h e hD.mem_functionField σ (θ := ((b • θ : InvariantIdeals.foliationLogDerivations K F _ P) :
    Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e))) ?_ (galoisTransport_spec hD hPA σ (b • θ))).symm
  intro x
  have e1 := galoisTransport_spec hD hPA σ θ x
  simp only [Submodule.coe_smul, Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul] at e1 ⊢
  rw [e1, kummerGroupRingEquiv_apply, kummerAct_map_mul σ b.2.2 ((θ : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e)) x).2.2]

theorem galoisTransport_inv_left (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A)
    (σ : KummerGroup K G m h e) (θ : InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) :
    galoisTransport hD hPA σ⁻¹ (galoisTransport hD hPA σ θ) = θ := by
  apply Subtype.ext
  refine tsharp_transport_unique K A G m h e hD.mem_functionField σ⁻¹ (galoisTransport_spec hD hPA σ⁻¹ (galoisTransport hD hPA σ θ)) ?_
  intro x
  have e1 := galoisTransport_spec hD hPA σ θ (kummerChartAct K A G m h e hD.mem_functionField σ⁻¹ x)
  have hx : kummerChartAct K A G m h e hD.mem_functionField σ (kummerChartAct K A G m h e hD.mem_functionField σ⁻¹ x) = x :=
    Subtype.ext (kummerAct_kummerAct_inv σ x.2.2)
  rw [hx] at e1
  rw [e1, kummerAct_inv_kummerAct σ ((θ : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e)) _).2.2]

theorem galoisTransport_inv_right (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A)
    (σ : KummerGroup K G m h e) (θ : InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) :
    galoisTransport hD hPA σ (galoisTransport hD hPA σ⁻¹ θ) = θ := by
  have := galoisTransport_inv_left hD hPA σ⁻¹ θ
  rwa [inv_inv] at this

noncomputable def galoisTransportAddEquiv (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A)
    (σ : KummerGroup K G m h e) :
    InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P ≃+ InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P where
  toFun := galoisTransport hD hPA σ
  invFun := galoisTransport hD hPA σ⁻¹
  left_inv := galoisTransport_inv_left hD hPA σ
  right_inv := galoisTransport_inv_right hD hPA σ
  map_add' := galoisTransport_add hD hPA σ

theorem tsharp_mem_freeLocus_of_comap_eq (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A)
    (Q₁ Q₂ : Ideal (kummerChart K A G m h e)) [hQ₁ : Q₁.IsPrime] [hQ₂ : Q₂.IsPrime]
    (h12 : Q₁.comap (Subalgebra.inclusion (le_kummerChart K A G m h e hD.mem_functionField)).toRingHom =
      Q₂.comap (Subalgebra.inclusion (le_kummerChart K A G m h e hD.mem_functionField)).toRingHom)
    (hfree : (⟨Q₁, hQ₁⟩ : PrimeSpectrum (kummerChart K A G m h e)) ∈
      Module.freeLocus (kummerChart K A G m h e) (InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P)) :
    (⟨Q₂, hQ₂⟩ : PrimeSpectrum (kummerChart K A G m h e)) ∈
      Module.freeLocus (kummerChart K A G m h e) (InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) := by
  obtain ⟨σ, hσ⟩ := exists_kummerGroup_conj_of_comap_eq K A (InvariantIdeals.boundaryIdeal A P) G m h e hD Q₁ Q₂ h12
  have key := mem_freeLocus_of_ringEquiv (kummerGroupRingEquiv K A G m h e hD.mem_functionField σ) (galoisTransportAddEquiv hD hPA σ)
    (fun b θ => galoisTransport_smul hD hPA σ b θ) ⟨Q₁, hQ₁⟩ hfree
  have hQ : PrimeSpectrum.comap ((kummerGroupRingEquiv K A G m h e hD.mem_functionField σ).symm : kummerChart K A G m h e →+*
      kummerChart K A G m h e) ⟨Q₁, hQ₁⟩ = ⟨Q₂, hQ₂⟩ := by
    ext y
    change (kummerGroupRingEquiv K A G m h e hD.mem_functionField σ).symm y ∈ Q₁ ↔ y ∈ Q₂
    rw [hσ]
    have : kummerChartAct K A G m h e hD.mem_functionField σ ((kummerGroupRingEquiv K A G m h e hD.mem_functionField σ).symm y) = y :=
      (kummerGroupRingEquiv K A G m h e hD.mem_functionField σ).apply_symm_apply y
    rw [this]
  rwa [hQ] at key

end TsharpAct

end Foliation.AllRanks.Global.FieldCriterion
