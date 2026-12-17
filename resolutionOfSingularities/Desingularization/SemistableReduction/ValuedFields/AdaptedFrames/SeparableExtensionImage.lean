import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoordinateFrame
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ResidueReduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

theorem separableHom_of_surjective (p : ℕ) [hp : Fact p.Prime] {K : Type u} [Field K] (φ : K →+* K)
    (hs : Function.Surjective φ) : SeparableHom p φ := by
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

theorem substitution_one {R : Type u} [CommRing R] (G : MvPolynomial (Fin m) R) :
    substitution (1 : Matrix (Fin m) (Fin m) R) G = G := by
  have : substitution (1 : Matrix (Fin m) (Fin m) R) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [substitution, Matrix.one_apply]
  rw [this]; rfl

theorem map_substitution {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    map f (substitution g G) = substitution (g.map f) (map f G) := by
  have : (map f).comp (substitution g).toRingHom = (substitution (g.map f)).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [substitution]
    · intro i; simp [substitution, map_sum]
  exact RingHom.congr_fun this G

theorem map_mem_extension {κ R S : Type u} [CommRing κ] [CommRing R] [CommRing S] (φ : κ →+* R)
    (f : R →+* S) (J : Set (MvPolynomial (Fin m) κ)) (G : MvPolynomial (Fin m) R)
    (hG : G ∈ extension φ J) : map f G ∈ extension (f.comp φ) J := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [map_map]; exact Submodule.subset_span ⟨g, hg, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hx

theorem extension_image {κ κ' R : Type u} [CommRing κ] [CommRing κ'] [CommRing R] (φ : κ' →+* R)
    (ψ : κ →+* κ') (J : Set (MvPolynomial (Fin m) κ)) :
    extension φ (map ψ '' J) = extension (φ.comp ψ) J := by
  unfold DimensionThree.extension
  simp only [Set.image_image, Function.comp_def, map_map]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ResidueReduction
