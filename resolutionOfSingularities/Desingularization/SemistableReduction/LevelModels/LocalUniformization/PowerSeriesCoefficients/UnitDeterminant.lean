import Mathlib
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BoxExponents

theorem exists_isUnit_det_of_forall_exists_isUnit_sum {R : Type*} [CommRing R] [IsLocalRing R] {B M : Type*} [Fintype B] [DecidableEq B]
    (h : B → M → R) (hind : ∀ c : B → R, (∃ b, IsUnit (c b)) → ∃ d, IsUnit (∑ b, c b * h b d)) :
    ∃ e : B → M, IsUnit (Matrix.det (Matrix.of fun β b => h b (e β))) := by
  classical
  let r := IsLocalRing.residue R
  let u : M → (B → IsLocalRing.ResidueField R) := fun d b => r (h b d)
  have hspan : Submodule.span (IsLocalRing.ResidueField R) (Set.range u) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let cbar : B → IsLocalRing.ResidueField R := fun b => φ (fun j => if b = j then 1 else 0)
    have hφx : ∀ x, φ x = ∑ b, cbar b * x b := fun x => by
      rw [LinearMap.pi_apply_eq_sum_univ φ x]
      exact Finset.sum_congr rfl fun b _ => by rw [smul_eq_mul, mul_comm]
    have hne0 : ∃ b, cbar b ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hφ0
      apply LinearMap.ext
      intro x
      rw [hφx]
      simp [hall]
    choose c hc using fun b => IsLocalRing.residue_surjective (cbar b)
    obtain ⟨b₀, hb₀⟩ := hne0
    obtain ⟨d, hd⟩ := hind c ⟨b₀, (IsLocalRing.residue_ne_zero_iff_isUnit (c b₀)).1
      (by rw [hc]; exact hb₀)⟩
    have h0 : r (∑ b, c b * h b d) = 0 := by
      rw [map_sum]
      simp_rw [map_mul]
      have e1 : (∑ b, r (c b) * r (h b d)) = φ (u d) := by
        rw [hφx]
        exact Finset.sum_congr rfl fun b _ => by rw [hc]
      rw [e1]
      exact LinearMap.mem_ker.1 (hφ (Submodule.subset_span ⟨d, rfl⟩))
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).2 hd) h0
  obtain ⟨s, hsu, hss, hsli⟩ := exists_linearIndependent (IsLocalRing.ResidueField R) (Set.range u)
  rw [hspan] at hss
  let bs := Module.Basis.mk hsli (by rw [Subtype.range_coe, hss])
  haveI : Finite s := Module.Finite.finite_basis bs
  haveI : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = Fintype.card B := by
    have := Module.finrank_eq_card_basis bs
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  let eq : B ≃ s := Fintype.equivOfCardEq hcard.symm
  have hex : ∀ β, ∃ d, u d = (eq β : B → IsLocalRing.ResidueField R) := fun β => hsu (eq β).2
  choose e he using hex
  refine ⟨e, ?_⟩
  have hli : LinearIndependent (IsLocalRing.ResidueField R)
      (fun β => (Matrix.of fun β b => r (h b (e β))) β) := by
    have : (fun β => (Matrix.of fun β b => r (h b (e β))) β) = (Subtype.val ∘ eq) := by
      funext β
      simp only [Function.comp]
      rw [← he β]
      rfl
    rw [this]
    exact hsli.comp eq eq.injective
  have hu := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  rw [Matrix.isUnit_iff_isUnit_det] at hu
  have : (Matrix.of fun β b => r (h b (e β))) = r.mapMatrix (Matrix.of fun β b => h b (e β)) := by
    ext; rfl
  rw [this, ← RingHom.map_det] at hu
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hu.ne_zero

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BoxExponents
