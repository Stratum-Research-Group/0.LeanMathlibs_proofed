import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.DeterminantCongruence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.SpanningDifferentials
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.JacobianDeterminant
open MvPolynomial Matrix KaehlerDifferential

universe u

section

variable {Q L : Type*} [CommRing Q] [CommRing L] [Algebra Q L] {a b : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.exists_jacobian_determinant (ψ : MvPolynomial (Fin a ⊕ Fin b) Q →ₐ[Q] L)
    (hψ : Submodule.span L (Set.range fun i => D Q L (ψ (X i))) = ⊤)
    (T : Fin b → L) (hT : ∀ k, T k - ψ (X (Sum.inr k)) ∈ Ideal.span (Set.range fun l => ψ (X (Sum.inl l)))) :
    ∃ Jd : L, Jd - 1 ∈ Ideal.span (Set.range fun l => ψ (X (Sum.inl l))) ∧
      ∀ i, Jd • D Q L (ψ (X i)) ∈
        Submodule.span L (Set.range fun j => D Q L (Sum.elim (fun l => ψ (X (Sum.inl l))) T j)) := by
  classical
  set bL : Fin a → L := fun l => ψ (X (Sum.inl l))
  set e : Fin a ⊕ Fin b → Ω[L⁄Q] := fun i => D Q L (ψ (X i))
  have hg : ∀ k, ∃ g : Fin a → L, ∑ l, g l * bL l = T k - ψ (X (Sum.inr k)) := fun k =>
    Ideal.mem_span_range_iff_exists_fun.1 (hT k)
  choose g hg using hg
  have hc : ∀ k l, ∃ c : Fin a ⊕ Fin b → L, ∑ i, c i • e i = D Q L (g k l) := fun k l =>
    (Submodule.mem_span_range_iff_exists_fun L).1 (by rw [hψ]; exact Submodule.mem_top)
  choose c hc using hc
  let M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) L := fun i j =>
    Sum.elim (fun l => if i = Sum.inl l then 1 else 0)
      (fun k => (if i = Sum.inr k then 1 else 0) + Sum.elim (fun l => g k l) (fun _ => 0) i + ∑ l, bL l * c k l i) j
  set v : Fin a ⊕ Fin b → Ω[L⁄Q] := fun j => D Q L (Sum.elim bL T j)
  have hv : ∀ j, v j = ∑ i, M i j • e i := by
    intro j
    rcases j with l | k
    · simp only [v, M, Sum.elim_inl, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    · have hTk : T k = ψ (X (Sum.inr k)) + ∑ l, g k l * bL l := by rw [hg k]; ring
      have h1 : ∑ i, (if i = Sum.inr k then (1 : L) else 0) • e i = e (Sum.inr k) := by
        simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have h2 : ∑ i, (Sum.elim (fun l => g k l) (fun _ => (0 : L)) i) • e i = ∑ l, g k l • D Q L (bL l) := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero]
        rfl
      have h3 : ∑ i, (∑ l, bL l * c k l i) • e i = ∑ l, bL l • D Q L (g k l) := by
        simp_rw [← hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
      have hM : ∀ i, M i (Sum.inr k) = (if i = Sum.inr k then 1 else 0) +
          Sum.elim (fun l => g k l) (fun _ => (0 : L)) i + ∑ l, bL l * c k l i := fun i => rfl
      show D Q L (T k) = ∑ i, M i (Sum.inr k) • e i
      simp_rw [hM, add_smul, Finset.sum_add_distrib]
      rw [h1, h2, h3, hTk, map_add, map_sum]
      simp_rw [Derivation.leibniz]
      rw [Finset.sum_add_distrib, add_assoc, add_comm (∑ l, g k l • D Q L (bL l))]
  refine ⟨M.det, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.det_sub_one_mem_of_block M _ ?_ ?_ ?_, fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.det_smul_mem_span e v M hv i⟩
  · intro l l'
    simp [M]
  · intro k l
    simp [M]
  · intro k k'
    have : M (Sum.inr k) (Sum.inr k') - (if k = k' then 1 else 0) = ∑ l, bL l * c k' l (Sum.inr k) := by
      simp [M]
    rw [this]
    exact Ideal.sum_mem _ (fun l _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.formallyEtale_of_localization {L' : Type*} [CommRing L'] [Algebra L L'] [Algebra Q L'] [IsScalarTower Q L L']
    {σ : Type*} [Fintype σ] (ψ : MvPolynomial σ Q →ₐ[Q] L) (hψ : (ψ : MvPolynomial σ Q →+* L).FormallyEtale)
    (w : σ → L) (Jd : L) (hJ : ∀ i, Jd • D Q L (ψ (X i)) ∈ Submodule.span L (Set.range fun j => D Q L (w j)))
    (hu : IsUnit (algebraMap L L' Jd)) (hloc : (algebraMap L L').FormallyEtale) :
    ((aeval (fun j => algebraMap L L' (w j)) : MvPolynomial σ Q →ₐ[Q] L') : MvPolynomial σ Q →+* L').FormallyEtale := by
  let ψL : MvPolynomial σ Q →ₐ[Q] L' := (IsScalarTower.toAlgHom Q L L').comp ψ
  have hψL : (ψL : MvPolynomial σ Q →+* L').FormallyEtale := RingHom.FormallyEtale.comp hψ hloc
  have hψLu : (ψL : MvPolynomial σ Q →+* L').FormallyUnramified := by
    letI := (ψL : MvPolynomial σ Q →+* L').toAlgebra
    haveI : Algebra.FormallyEtale (MvPolynomial σ Q) L' := hψL
    exact inferInstanceAs (Algebra.FormallyUnramified (MvPolynomial σ Q) L')
  have hE := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.span_differentials_eq_top_of_formallyUnramified_algHom ψL hψLu
  set W := Submodule.span L' (Set.range fun j => D Q L' ((aeval (fun j => algebraMap L L' (w j)) :
    MvPolynomial σ Q →ₐ[Q] L') (X j)))
  have hle : Submodule.span L (Set.range fun j => D Q L (w j)) ≤
      (W.restrictScalars L).comap (KaehlerDifferential.map Q Q L L') := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show KaehlerDifferential.map Q Q L L' (D Q L (w j)) ∈ W
    rw [KaehlerDifferential.map_D]
    exact Submodule.subset_span ⟨j, by simp⟩
  have hmem : ∀ i, D Q L' (ψL (X i)) ∈ W := by
    intro i
    have h1 := hle (hJ i)
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, LinearMap.map_smul_of_tower,
      KaehlerDifferential.map_D] at h1
    rw [← algebraMap_smul L' Jd] at h1
    obtain ⟨u, hu'⟩ := hu
    have h2 := W.smul_mem (↑u⁻¹ : L') h1
    rw [← hu', smul_smul, Units.inv_mul, one_smul] at h2
    exact h2
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← hE, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.formallyEtale_of_span_differentials_of_formallyEtale ψL _ hψL htop

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.JacobianDeterminant
