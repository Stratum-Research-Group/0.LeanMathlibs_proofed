import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeTransport
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

variable {Λ : Type u} [CommRing Λ]

theorem fiberCondition_rescale (x₀ : Fin S.jetData.rank → Λ) (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (t : Λ) (u : Λˣ) (h : S.InFormalFiber x₀ σ t) :
    S.InFormalFiber (fun l => x₀ l * ((u⁻¹ : Λˣ) : Λ) ^ (S.jetData.degree l).2) σ ((u : Λ) * t) := by
  obtain ⟨lam, hlam, hfib⟩ := h
  subst hlam
  have term : ∀ (a : powerSubalgebra k Q.baseIdeal q) (l : Fin S.jetData.rank) (d : ℕ),
      (a ≠ 0 → (S.jetData.degree l).2 = d) →
        σ a * (lam.coords l * ((u⁻¹ : Λˣ) : Λ) ^ (S.jetData.degree l).2) =
          σ a * lam.coords l * ((u⁻¹ : Λˣ) : Λ) ^ d := by
    intro a l d hd
    by_cases ha : a = 0
    · simp [ha]
    · rw [hd ha]; ring
  have huv : (u : Λ) * ((u⁻¹ : Λˣ) : Λ) = 1 := by simp
  refine ⟨⟨fun l => lam.coords l * ((u⁻¹ : Λˣ) : Λ) ^ (S.jetData.degree l).2, ?_, ?_, ?_⟩, rfl, ?_⟩
  · rw [← lam.unit_relation]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [term _ l 0 (fun ha => by rw [S.jetData.unitCoeff_degree l ha]; rfl), pow_zero, mul_one]
  · intro i j hij
    calc lam.coords i * ((u⁻¹ : Λˣ) : Λ) ^ (S.jetData.degree i).2 *
          (lam.coords j * ((u⁻¹ : Λˣ) : Λ) ^ (S.jetData.degree j).2)
        = (lam.coords i * lam.coords j) *
            ((u⁻¹ : Λˣ) : Λ) ^ ((S.jetData.degree i).2 + (S.jetData.degree j).2) := by ring
      _ = (∑ l, σ (S.jetData.mulCoeff i j l) * lam.coords l) *
            ((u⁻¹ : Λˣ) : Λ) ^ ((S.jetData.degree i).2 + (S.jetData.degree j).2) := by
          rw [lam.mul_relation i j hij]
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => (term _ l _ (fun ha => ?_)).symm
          rw [S.jetData.mulCoeff_degree i j l ha, Prod.snd_add]
  · obtain ⟨i, j, ⟨n, hi⟩, ⟨n', hj⟩, hu⟩ := lam.coords_spec
    refine ⟨i, j, ⟨n, hi⟩, ⟨n', hj⟩, ?_⟩
    rw [hi, hj]
    have e : lam.coords i * ((u⁻¹ : Λˣ) : Λ) ^ (n + 1, 0).2 *
        (lam.coords j * ((u⁻¹ : Λˣ) : Λ) ^ (0, n' + 1).2) =
        (lam.coords i * lam.coords j) * ((u⁻¹ : Λˣ) : Λ) ^ (n' + 1) := by
      simp only [pow_zero, mul_one]; ring
    rw [e]
    exact hu.mul ((Units.isUnit u⁻¹).pow _)
  · intro i n n' hi
    dsimp only
    calc ∑ l, σ (S.jetData.levelMap i l) *
          (lam.coords l * ((u⁻¹ : Λˣ) : Λ) ^ (S.jetData.degree l).2)
        = ∑ l, σ (S.jetData.levelMap i l) * lam.coords l * ((u⁻¹ : Λˣ) : Λ) ^ n' := by
          refine Finset.sum_congr rfl fun l _ => term _ l n' (fun ha => ?_)
          obtain ⟨a, b, ha1, ha2⟩ := S.jetData.levelMap_degree i l ha
          rw [hi] at ha1
          have hb := congrArg Prod.snd ha1
          simp only at hb
          rw [ha2]
          simp only
          omega
      _ = (∑ l, σ (S.jetData.levelMap i l) * lam.coords l) * ((u⁻¹ : Λˣ) : Λ) ^ n' := by
          rw [Finset.sum_mul]
      _ = t * lam.coords i * ((u⁻¹ : Λˣ) : Λ) ^ n' := by rw [hfib i n n' hi]
      _ = (u : Λ) * t * (lam.coords i * ((u⁻¹ : Λˣ) : Λ) ^ (S.jetData.degree i).2) := by
          rw [hi]
          simp only [pow_succ]
          linear_combination (-(t * lam.coords i * ((u⁻¹ : Λˣ) : Λ) ^ n')) * huv

theorem fiberCondition_transport [IsLocalRing Λ] (ε : S.jetData.BasisChange Λ) (μ : Fin S.jetData.rank → Λ) (t : Λ) (h : S.InFormalFiber μ ε.source t) :
    S.InFormalFiber (Matrix.vecMul μ ε.matrix⁻¹) ε.target t := by
  obtain ⟨lam, hlam, hfib⟩ := h
  obtain ⟨lam', hlam', -⟩ := existsUnique_transport_of_jetBasisChange _ S.jetData Λ ε lam
  have hM : IsUnit ε.matrix := ε.matrix_unitCoeff
  have hdet : IsUnit ε.matrix.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hμ : ∀ l, μ l = ∑ s, ε.matrix s l * lam'.coords s := fun l => by
    rw [← hlam]; exact hlam' l
  have hcoords : Matrix.vecMul μ ε.matrix⁻¹ = lam'.coords := by
    have e : μ = Matrix.vecMul lam'.coords ε.matrix := by
      funext l
      rw [hμ l]
      simp only [Matrix.vecMul, dotProduct, mul_comm]
    rw [e, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
  refine ⟨lam', hcoords.symm, ?_⟩
  rw [hcoords]
  have key : ∀ i, (S.jetData.degree i).2 ≠ 0 →
      ∑ a, ε.matrix a i * (∑ s, ε.target (S.jetData.levelMap a s) * lam'.coords s - t * lam'.coords a) = 0 := by
    intro i hi2
    obtain ⟨n, n', hi⟩ : ∃ n n', S.jetData.degree i = (n, n' + 1) :=
      ⟨(S.jetData.degree i).1, (S.jetData.degree i).2 - 1, Prod.ext rfl (by simp only; omega)⟩
    have h1 := hfib i n n' hi
    simp only [hμ] at h1
    have h2 : ∑ l, ε.source (S.jetData.levelMap i l) * ∑ s, ε.matrix s l * lam'.coords s =
        ∑ a, ε.matrix a i * ∑ s, ε.target (S.jetData.levelMap a s) * lam'.coords s := by
      calc _ = ∑ s, (∑ l, ε.matrix s l * ε.source (S.jetData.levelMap i l)) * lam'.coords s := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ s, (∑ a, ε.matrix a i * ε.target (S.jetData.levelMap a s)) * lam'.coords s :=
            Finset.sum_congr rfl fun s _ => by rw [ε.matrix_levelMap i s]
        _ = _ := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← h2, h1, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun a _ => by ring
  classical
  let v : Fin S.jetData.rank → Λ := fun a =>
    if (S.jetData.degree a).2 = 0 then 0
    else ∑ s, ε.target (S.jetData.levelMap a s) * lam'.coords s - t * lam'.coords a
  have hv : v = 0 := by
    refine eq_of_transpose_mul_eq_of_isUnit ε.matrix hM v 0 fun i => ?_
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    by_cases hi2 : (S.jetData.degree i).2 = 0
    · refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hM0 : ε.matrix a i = 0
      · simp [hM0]
      · have hd := ε.matrix_degree a i hM0
        simp [v, hd, hi2]
    · rw [← key i hi2]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hM0 : ε.matrix a i = 0
      · simp [hM0]
      · have hd := ε.matrix_degree a i hM0
        simp [v, hd, hi2]
  intro i n n' hi
  have hvi := congrFun hv i
  have hi2 : (S.jetData.degree i).2 ≠ 0 := by rw [hi]; simp
  simp only [v, if_neg hi2, Pi.zero_apply] at hvi
  exact sub_eq_zero.mp hvi

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
