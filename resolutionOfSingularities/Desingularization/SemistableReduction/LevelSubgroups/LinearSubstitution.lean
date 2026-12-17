import Desingularization.SemistableReduction.LevelSubgroups.EchelonBasesAndCanonicalSubgroups

open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

theorem isSeparableHom_of_surjective (p : ℕ) [hp : Fact p.Prime] {K : Type u} [Field K] (φ : K →+* K)
    (hs : Function.Surjective φ) : IsSeparableHom p φ := by
  intro t x hx c hc
  have hx0 : ∀ i, x i ≠ 0 := by
    intro i h0
    have := hx (Pi.single i 1) (by
      rw [Finset.sum_eq_single i]
      · simp [h0]
      · intro b _ hb; simp [hb]
      · simp)
    have := congrFun this i
    simp at this
  choose ψ hψ using hs
  have key := hx (fun i => ψ (φ (c i) * x i ^ (p - 1))) (by
    rw [← hc]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hψ, mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le])
  funext i
  have h1 := congrFun key i
  simp only [Pi.zero_apply] at h1
  have h2 : φ (c i) * x i ^ (p - 1) = 0 := by rw [← hψ (φ (c i) * x i ^ (p - 1)), h1, map_zero]
  rcases mul_eq_zero.mp h2 with h | h
  · exact (map_eq_zero φ).mp h
  · exact absurd (pow_eq_zero_iff (by have := hp.out.two_le; omega) |>.mp h) (hx0 i)

variable {m : ℕ}

theorem linearSubst_one {R : Type u} [CommRing R] (G : MvPolynomial (Fin m) R) :
    linearSubst (1 : Matrix (Fin m) (Fin m) R) G = G := by
  have : linearSubst (1 : Matrix (Fin m) (Fin m) R) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [linearSubst, Matrix.one_apply]
  rw [this]; rfl

theorem map_linearSubst {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    map f (linearSubst g G) = linearSubst (g.map f) (map f G) := by
  have : (map f).comp (linearSubst g).toRingHom = (linearSubst (g.map f)).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [linearSubst]
    · intro i; simp [linearSubst, map_sum]
  exact RingHom.congr_fun this G

theorem map_mem_spanMap_comp {κ R S : Type u} [CommRing κ] [CommRing R] [CommRing S] (φ : κ →+* R)
    (f : R →+* S) (J : Set (MvPolynomial (Fin m) κ)) (G : MvPolynomial (Fin m) R)
    (hG : G ∈ spanMap φ J) : map f G ∈ spanMap (f.comp φ) J := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [map_map]; exact Submodule.subset_span ⟨g, hg, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hx

theorem spanMap_image_map {κ κ' R : Type u} [CommRing κ] [CommRing κ'] [CommRing R] (φ : κ' →+* R)
    (ψ : κ →+* κ') (J : Set (MvPolynomial (Fin m) κ)) :
    spanMap φ (map ψ '' J) = spanMap (φ.comp ψ) J := by
  unfold UnipotentFrames.spanMap
  simp only [Set.image_image, Function.comp_def, map_map]

end Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction
