import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.LinearAlgebra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.LocalizedDifferentials
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.DifferentialsLift
open KaehlerDifferential TensorProduct IsLocalRing

section

variable {Q A L : Type*} [CommRing Q] [CommRing A] [CommRing L] [Algebra Q A] [Algebra A L] [Algebra Q L]
  [IsScalarTower Q A L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_lift_span_differentials_eq_top (q : Ideal A) [q.IsPrime] [IsLocalization.AtPrime L q]
    {σ : Type*} [Fintype σ] (g : σ → A)
    (hg : Submodule.span A (Set.range fun i => D Q A (g i)) = ⊤)
    (J : Ideal A) (hJ : J ≤ q) (f : σ → A)
    (hH : ∀ a : A, D Q A a ∈ Submodule.span A (Set.range fun i => D Q A (f i)) ⊔
      J • (⊤ : Submodule A Ω[A⁄Q]) ⊔ Submodule.span A (D Q A '' (J : Set A))) :
    ∃ y : σ → L, (∀ i, y i - algebraMap A L (f i) ∈ J.map (algebraMap A L)) ∧
      Submodule.span L (Set.range fun i => D Q L (y i)) = ⊤ := by
  classical
  have hloc : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L q
  let ι1 := TensorProduct.mk L (ResidueField L) Ω[L⁄Q] 1
  have hΩL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.span_differentials_localization_eq_top (L := L) q.primeCompl g hg
  have hfin : Module.Finite L Ω[L⁄Q] := ⟨by rw [← hΩL]; exact Submodule.fg_span (Set.finite_range _)⟩
  have hspanV : Submodule.span (ResidueField L)
      (Set.range fun i => ι1 (D Q L (algebraMap A L (g i)))) = ⊤ := by
    have := congrArg (Submodule.baseChange (ResidueField L)) hΩL
    rw [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] at this
    exact this
  have hfd : FiniteDimensional (ResidueField L) (ResidueField L ⊗[L] Ω[L⁄Q]) :=
    ⟨by rw [← hspanV]; exact Submodule.fg_span (Set.finite_range _)⟩
  have hdim : Module.finrank (ResidueField L) (ResidueField L ⊗[L] Ω[L⁄Q]) ≤ Fintype.card σ := by
    have := finrank_range_le_card (R := ResidueField L) (fun i => ι1 (D Q L (algebraMap A L (g i))))
    rwa [Set.finrank, hspanV, finrank_top] at this
  let u : σ → ResidueField L ⊗[L] Ω[L⁄Q] := fun i => ι1 (D Q L (algebraMap A L (f i)))
  let D' : Submodule (ResidueField L) (ResidueField L ⊗[L] Ω[L⁄Q]) :=
    Submodule.span (ResidueField L) ((fun j => ι1 (D Q L (algebraMap A L j))) '' (J : Set A))
  have hUD : Submodule.span (ResidueField L) (Set.range u) ⊔ D' = ⊤ := by
    rw [eq_top_iff]
    have htop := congrArg (Submodule.baseChange (ResidueField L))
      (span_range_map_derivation_of_isLocalization Q A L q.primeCompl)
    rw [Submodule.baseChange_span, Submodule.baseChange_top] at htop
    rw [← htop, Submodule.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    let W : Submodule A Ω[A⁄Q] :=
      ((((Submodule.span (ResidueField L) (Set.range u) ⊔ D').restrictScalars L).comap ι1).restrictScalars A).comap
        (map Q Q A L)
    have hle : Submodule.span A (Set.range fun i => D Q A (f i)) ⊔ J • (⊤ : Submodule A Ω[A⁄Q]) ⊔
        Submodule.span A (D Q A '' (J : Set A)) ≤ W := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, by simp [u, ι1, map_D]⟩)
      · refine Submodule.smul_le.mpr fun r hr n _ => ?_
        have h0 : ι1 (map Q Q A L (r • n)) = 0 := by
          rw [LinearMap.map_smul_of_tower, ← algebraMap_smul L r, LinearMap.map_smul]
          exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.smul_residueField_tensor_eq_zero _
            ((IsLocalization.AtPrime.to_map_mem_maximal_iff L q r).mpr (hJ hr)) _
        simp only [W, Submodule.mem_comap, Submodule.restrictScalars_mem]
        rw [h0]; exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, hj, by simp [ι1, map_D]⟩)
    exact hle (hH a)
  obtain ⟨w, hwD, hspan⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_correction_span_eq_top hdim u D' hUD
  have hw : ∀ i, ∃ (n : ℕ) (c : Fin n → ResidueField L) (j : Fin n → A), (∀ k, j k ∈ J) ∧
      ∑ k, c k • ι1 (D Q L (algebraMap A L (j k))) = w i := by
    intro i
    obtain ⟨n, c, x, hx⟩ := Submodule.mem_span_set'.mp (hwD i)
    choose j hj hjx using fun k => (x k).2
    exact ⟨n, c, j, hj, by rw [← hx]; simp only [hjx]⟩
  choose n c j hj hsum using hw
  choose c' hc' using fun i k => IsLocalRing.residue_surjective (c i k)
  let y : σ → L := fun i => algebraMap A L (f i) + ∑ k, c' i k * algebraMap A L (j i k)
  refine ⟨y, fun i => ?_, ?_⟩
  · simp only [y, add_sub_cancel_left]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hj i k))
  have hcomp : ∀ i, ι1 (D Q L (y i)) = (u + w) i := by
    intro i
    have hz : ∀ k, ι1 (algebraMap A L (j i k) • D Q L (c' i k)) = 0 := fun k => by
      rw [LinearMap.map_smul]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.smul_residueField_tensor_eq_zero _
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff L q _).mpr (hJ (hj i k))) _
    have hc : ∀ k, ι1 (c' i k • D Q L (algebraMap A L (j i k))) =
        c i k • ι1 (D Q L (algebraMap A L (j i k))) := fun k => by
      rw [LinearMap.map_smul, ← hc' i k, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
    simp only [y, map_add, map_sum, Derivation.leibniz, hz, hc, add_zero, Pi.add_apply, u, hsum]
  have himg : (⇑ι1 '' Set.range fun i => D Q L (y i)) = Set.range (u + w) := by
    rw [← Set.range_comp]; congr 1; funext i; exact hcomp i
  rw [← IsLocalRing.map_tensorProduct_mk_eq_top, Submodule.map_span]
  change Submodule.span L (⇑ι1 '' _) = ⊤
  rw [himg, ← Submodule.restrictScalars_span L (ResidueField L) IsLocalRing.residue_surjective, hspan,
    Submodule.restrictScalars_top]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.DifferentialsLift
