import Desingularization.LogResolution.LogChartAlgebra.LinearExtension
import Desingularization.CommutativeAlgebra.FarkasWeyl
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

def dotProductHom {r : ℕ} (x : Fin r → ℤ) : (Fin r → ℤ) →+ ℤ where
  toFun y := ∑ l, x l * y l
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

theorem dotProductHom_apply {r : ℕ} (x y : Fin r → ℤ) : dotProductHom x y = ∑ l, x l * y l := rfl

theorem dotProductHom_comm {r : ℕ} (x y : Fin r → ℤ) : dotProductHom x y = dotProductHom y x := by
  simp only [dotProductHom_apply, mul_comm]

theorem dotProductHom_single {r : ℕ} (x : Fin r → ℤ) (l : Fin r) : dotProductHom x (Pi.single l 1) = x l := by
  simp [dotProductHom_apply, Pi.single_apply]

def faceSubmonoid {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin r → ℤ)) (h0 : (0 : Fin r → ℤ) ∈ F)
    (hF : ∀ a ∈ Q, ∀ b ∈ Q, (a + b ∈ F ↔ a ∈ F ∧ b ∈ F)) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | a ∈ Q ∧ a ∈ F}
  zero_mem' := ⟨Q.zero_mem, h0⟩
  add_mem' ha hb := ⟨Q.add_mem ha.1 hb.1, (hF _ ha.1 _ hb.1).2 ⟨ha.2, hb.2⟩⟩

theorem exists_functional_pos_of_not_mem_face {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin r → ℤ)) (h0 : (0 : Fin r → ℤ) ∈ F)
    (hF : ∀ a ∈ Q, ∀ b ∈ Q, (a + b ∈ F ↔ a ∈ F ∧ b ∈ F)) (s : Finset (Fin r → ℤ)) (hs : ↑s ⊆ (Q : Set (Fin r → ℤ)))
    (g : Fin r → ℤ) (hg : g ∈ Q) (hgF : g ∉ F) :
    ∃ lam : (Fin r → ℤ) →+ ℤ, (∀ x ∈ s, 0 ≤ lam x) ∧ (∀ x ∈ s, x ∈ F → lam x = 0) ∧ 0 < lam g := by
  classical
  by_contra hne
  push Not at hne
  let φ : Bool × s → (Fin r → ℤ) →+ ℤ := fun i =>
    if i.1 then dotProductHom (i.2 : Fin r → ℤ) else if (i.2 : Fin r → ℤ) ∈ F then -dotProductHom (i.2 : Fin r → ℤ) else 0
  let u : (Fin r → ℤ) →+ ℚ := (Int.castAddHom ℚ).comp (-dotProductHom g)
  have hu : ∀ y, (∀ i, 0 ≤ φ i y) → 0 ≤ u y := by
    intro y hy
    have h1 : ∀ x ∈ s, 0 ≤ dotProductHom y x := fun x hx => by
      have := hy (true, ⟨x, hx⟩); simpa [φ, dotProductHom_comm] using this
    have h2 : ∀ x ∈ s, x ∈ F → dotProductHom y x = 0 := fun x hx hxF => by
      have a1 := h1 x hx
      have a2 := hy (false, ⟨x, hx⟩)
      simp only [φ, hxF, if_true, Bool.false_eq_true, if_false, AddMonoidHom.neg_apply] at a2
      rw [dotProductHom_comm] at a2; omega
    have := hne (dotProductHom y) h1 h2
    simp only [u, AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, Int.coe_castAddHom, Int.cast_neg]
    rw [dotProductHom_comm]; exact_mod_cast (by omega : 0 ≤ -(_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.dotProductHom y g))
  obtain ⟨c, hc0, hc⟩ := StarSubdivision.exists_nonneg_coeffs_of_farkasLemma Desingularization.CommutativeAlgebraAndCones.RationalCones.farkasLemma φ u hu
  let e := Fintype.equivFin (Bool × s)
  obtain ⟨d, hd, z, hz⟩ := StarSubdivision.exists_pos_intCast_eq_mul (fun j => c (e.symm j))
  let zz : Bool × s → ℤ := fun i => z (e i)
  have hzz : ∀ i, (zz i : ℚ) = d * c i := fun i => by simp [zz, hz]
  have hzz0 : ∀ i, 0 ≤ zz i := fun i => by
    have : (0 : ℚ) ≤ zz i := by rw [hzz]; exact mul_nonneg (by positivity) (hc0 i)
    exact_mod_cast this
  have hid : ∀ y, -((d : ℤ) * dotProductHom g y) = ∑ i, zz i * φ i y := by
    intro y
    have h := hc y
    have h' : ((-((d : ℤ) * dotProductHom g y) : ℤ) : ℚ) = ((∑ i, zz i * φ i y : ℤ) : ℚ) := by
      push_cast
      simp only [hzz]
      simp only [u, AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, Int.coe_castAddHom, Int.cast_neg] at h
      have e1 : ∑ x, (d : ℚ) * c x * ((φ x y : ℤ) : ℚ) = d * ∑ x, c x * ((φ x y : ℤ) : ℚ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e1, ← h]; ring
    exact_mod_cast h'
  let P : Fin r → ℤ := ∑ x : s, zz (true, x) • (x : Fin r → ℤ)
  let N : Fin r → ℤ := ∑ x : s, (if (x : Fin r → ℤ) ∈ F then zz (false, x) • (x : Fin r → ℤ) else 0)
  have hw : d • g + P = N := by
    funext l
    have h := hid (Pi.single l 1)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, φ, if_true, Bool.false_eq_true, if_false] at h
    simp only [P, N, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    simp only [dotProductHom_single] at h
    have h3 : ∀ x : s, zz (false, x) * ((if (x : Fin r → ℤ) ∈ F then -dotProductHom (x : Fin r → ℤ) else 0 :
        (Fin r → ℤ) →+ ℤ) (Pi.single l 1)) = -((if (x : Fin r → ℤ) ∈ F then zz (false, x) • (x : Fin r → ℤ)
        else 0) l) := fun x => by
      split_ifs <;> simp [dotProductHom_single]
    simp only [h3, Finset.sum_neg_distrib] at h
    simp only [Pi.mul_apply, Pi.natCast_apply]
    linarith
  let FS := faceSubmonoid Q F h0 hF
  have hP : P ∈ Q := Q.sum_mem fun x _ => StarSubdivision.zsmul_mem_of_nonneg (hzz0 _) (hs x.2)
  have hN : N ∈ FS := FS.sum_mem fun x _ => by
    split_ifs with hx
    · exact StarSubdivision.zsmul_mem_of_nonneg (hzz0 _) (⟨hs x.2, hx⟩ : (x : Fin r → ℤ) ∈ FS)
    · exact FS.zero_mem
  have hdg : d • g ∈ Q := Q.nsmul_mem hg d
  have h1 : d • g ∈ F := ((hF _ hdg _ hP).1 (hw ▸ hN.2)).1
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [succ_nsmul'] at h1
  exact hgF ((hF _ hg _ (Q.nsmul_mem hg d')).1 h1).1

theorem exists_functional_exposing_face {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : Q.FG) (F : Set (Fin r → ℤ)) (h0 : (0 : Fin r → ℤ) ∈ F)
    (hF : ∀ a ∈ Q, ∀ b ∈ Q, (a + b ∈ F ↔ a ∈ F ∧ b ∈ F)) :
    ∃ lam : (Fin r → ℤ) →+ ℤ, ∀ q ∈ Q, 0 ≤ lam q ∧ (lam q = 0 ↔ q ∈ F) := by
  classical
  obtain ⟨s, hs, -⟩ := hQ.exists_minimal_closure_eq
  have hsQ : ↑s ⊆ (Q : Set (Fin r → ℤ)) := hs ▸ AddSubmonoid.subset_closure
  let L : (Fin r → ℤ) → (Fin r → ℤ) →+ ℤ := fun g =>
    if h : g ∈ Q ∧ g ∉ F then (exists_functional_pos_of_not_mem_face Q F h0 hF s hsQ g h.1 h.2).choose else 0
  have hL0 : ∀ g, ∀ x ∈ s, 0 ≤ L g x := fun g x hx => by
    simp only [L]; split_ifs with h
    · exact (exists_functional_pos_of_not_mem_face Q F h0 hF s hsQ g h.1 h.2).choose_spec.1 x hx
    · simp
  have hLF : ∀ g, ∀ x ∈ s, x ∈ F → L g x = 0 := fun g x hx hxF => by
    simp only [L]; split_ifs with h
    · exact (exists_functional_pos_of_not_mem_face Q F h0 hF s hsQ g h.1 h.2).choose_spec.2.1 x hx hxF
    · simp
  have hLp : ∀ g ∈ s, g ∉ F → 0 < L g g := fun g hg hgF => by
    simp only [L]; split_ifs with h
    · exact (exists_functional_pos_of_not_mem_face Q F h0 hF s hsQ g h.1 h.2).choose_spec.2.2
    · exact absurd ⟨hsQ hg, hgF⟩ h
  let lam : (Fin r → ℤ) →+ ℤ := ∑ g ∈ s, L g
  have happ : ∀ x, lam x = ∑ g ∈ s, L g x := fun x => by simp [lam]
  have hgen : ∀ x ∈ s, 0 ≤ lam x ∧ (lam x = 0 ↔ x ∈ F) := fun x hx => by
    rw [happ]
    refine ⟨Finset.sum_nonneg fun g _ => hL0 g x hx, ⟨fun h => ?_, fun hxF =>
      Finset.sum_eq_zero fun g _ => hLF g x hx hxF⟩⟩
    by_contra hxF
    have := Finset.single_le_sum (f := fun g => L g x) (fun g _ => hL0 g x hx) hx
    have := hLp x hx hxF
    omega
  refine ⟨lam, fun q hq => ?_⟩
  rw [← hs] at hq
  induction hq using AddSubmonoid.closure_induction with
  | mem x hx => exact hgen x hx
  | zero => exact ⟨by simp, fun _ => h0, fun _ => by simp⟩
  | add a b ha hb iha ihb =>
    have haQ : a ∈ Q := hs ▸ ha
    have hbQ : b ∈ Q := hs ▸ hb
    rw [map_add, hF a haQ b hbQ]
    refine ⟨add_nonneg iha.1 ihb.1, ⟨fun h => ⟨iha.2.1 (by linarith [iha.1, ihb.1]),
      ihb.2.1 (by linarith [iha.1, ihb.1])⟩, fun h => by rw [iha.2.2 h.1, ihb.2.2 h.2]; simp⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
