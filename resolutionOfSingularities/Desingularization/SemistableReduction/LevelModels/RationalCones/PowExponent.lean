import Desingularization.SemistableReduction.LevelModels.RationalCones.UnimodularTriangulation
import Desingularization.SemistableReduction.LevelModels.RationalCones.LatticeForms

namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
open Desingularization.SemistableReduction.KnudsenMumfordWaterman

def powExponent {r₀ : ℕ} (c : ℕ) (a : Fin (r₀ + 1) → ℤ) : Fin (r₀ + 1) → ℤ :=
  fun j => if j = Fin.last r₀ then a j else (c : ℤ) * a j

theorem exists_addEquiv_powExponent_of_maximal_cell {r₀ r : ℕ} (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) {Vc : Finset (Fin r → ℤ)}
    {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ} {T : Finset (Finset (Fin r → ℤ))} (h : IsUnimodularTriangulation Vc ℓ c T)
    (hV : IsFullDimensional Vc) (hc : 1 ≤ c) (hℓ : E (Pi.single (Fin.last r₀) 1) = ℓ)
    {s : Finset (Fin r → ℤ)} (hs : s ∈ T) (hmax : ∀ t ∈ T, s ⊆ t → t = s) :
    ∃ F : (Fin (r₀ + 1) → ℤ) ≃+ (s → ℤ), (∀ a (v : s), (c : ℤ) * F a v = E (powExponent c a) v) ∧
      F (Pi.single (Fin.last r₀) 1) = fun _ => 1 := by
  classical
  obtain ⟨X, -, hX2, -, hX4, hX5, -⟩ := exists_dualForms_of_isUnimodularTriangulation h hV hc hs hmax
  have hht : ∀ v ∈ s, ℓ v = c := (h.2.1 s hs).2.1
  have hcn : c ≠ 0 := by omega
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast hcn
  set e : Fin (r₀ + 1) → ℤ := Pi.single (Fin.last r₀) 1 with he
  have hsc : ∀ a, powExponent c a = (c : ℤ) • (a - a (Fin.last r₀) • e) + a (Fin.last r₀) • e := by
    intro a; funext j
    by_cases hj : j = Fin.last r₀
    · subst hj; simp [powExponent, he]
    · simp [powExponent, he, hj]
  let F0 : (Fin (r₀ + 1) → ℤ) →+ (s → ℤ) :=
    { toFun := fun a v => E (a - a (Fin.last r₀) • e) v + a (Fin.last r₀)
      map_zero' := by funext v; simp
      map_add' := by
        intro a b; funext v
        have : a + b - (a + b) (Fin.last r₀) • e = (a - a (Fin.last r₀) • e) + (b - b (Fin.last r₀) • e) := by
          simp only [Pi.add_apply, add_smul]; abel
        show E (a + b - (a + b) (Fin.last r₀) • e) v + (a + b) (Fin.last r₀) =
          (E (a - a (Fin.last r₀) • e) v + a (Fin.last r₀)) + (E (b - b (Fin.last r₀) • e) v + b (Fin.last r₀))
        rw [this, map_add]
        simp only [AddMonoidHom.add_apply, Pi.add_apply]; ring }
  have hF0 : ∀ a (v : s), (c : ℤ) * F0 a v = E (powExponent c a) v := by
    intro a v
    rw [hsc a, map_add, map_zsmul, map_zsmul, hℓ]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul, hht v.1 v.2]
    show (c : ℤ) * (E (a - a (Fin.last r₀) • e) v + a (Fin.last r₀)) = _
    ring
  have hscinj : ∀ a : Fin (r₀ + 1) → ℤ, powExponent c a = 0 → a = 0 := by
    intro a ha; funext j
    have := congrFun ha j
    by_cases hj : j = Fin.last r₀
    · simpa [powExponent, hj] using this
    · simpa [powExponent, hj, hcn] using this
  have hinj : Function.Injective F0 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply hscinj
    apply E.injective
    rw [map_zero]
    refine AddMonoidHom.ext fun n => ?_
    have h1 := hX4 (E (powExponent c a)) n
    have h2 : ∑ v ∈ s, X v n * E (powExponent c a) v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have := hF0 a ⟨v, hv⟩
      rw [ha] at this
      simp only [Pi.zero_apply, mul_zero] at this
      rw [← this, mul_zero]
    rw [h2] at h1
    simpa [hcn] using h1
  have hsurj : Function.Surjective F0 := by
    intro u
    let φ : (Fin r → ℤ) →+ ℤ := ∑ v : s, u v • X v.1
    have hφ : ∀ w : s, φ w = (c : ℤ) * u w := by
      intro w
      simp only [φ, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single w]
      · rw [hX2 w.1 w.2 w.1 w.2, if_pos rfl]; ring
      · intro v _ hv
        rw [hX2 v.1 v.2 w.1 w.2, if_neg (fun hh => hv (Subtype.ext hh)), mul_zero]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    set b := E.symm φ with hb
    have hEb : E b = φ := by rw [hb, AddEquiv.apply_symm_apply]
    let x : Fin (r₀ + 1) → Fin r → ℤ := fun j i => (E.symm (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) i)) j
    have hx : ∀ (b' : Fin (r₀ + 1) → ℤ) j, E b' (x j) = b' j := by
      intro b' j
      have h1 : b' = ∑ i, (E b' (Pi.single i 1)) • E.symm (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) i) := by
        apply E.injective
        rw [map_sum]
        simp only [map_zsmul, AddEquiv.apply_symm_apply]
        exact addMonoidHom_eq_sum_single_smul_eval (E b')
      have h2 : E b' (x j) = ∑ i, (E b' (Pi.single i 1)) * x j i := by
        conv_lhs => rw [addMonoidHom_eq_sum_single_smul_eval (E b')]
        simp [AddMonoidHom.finsetSum_apply]
      rw [h2]
      conv_rhs => rw [h1]
      simp [Finset.sum_apply, x]
    have hdiv : ∀ j, j ≠ Fin.last r₀ → (c : ℤ) ∣ b j := by
      intro j hj
      have hl : ℓ (x j) = 0 := by rw [← hℓ, hx, he]; simp [Pi.single_apply, hj]
      rw [← hx b j, hEb]
      simp only [φ, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.dvd_sum fun v _ => Dvd.dvd.mul_left (hX5 (x j) (by rw [hl]; exact dvd_zero _) v.1 v.2) _
    choose! q hq using hdiv
    refine ⟨fun j => if j = Fin.last r₀ then b j else q j, ?_⟩
    funext v
    have h3 : powExponent c (fun j => if j = Fin.last r₀ then b j else q j) = b := by
      funext j
      by_cases hj : j = Fin.last r₀
      · simp [powExponent, hj]
      · simp [powExponent, hj, ← hq j hj]
    have h4 := hF0 (fun j => if j = Fin.last r₀ then b j else q j) v
    rw [h3, hEb, hφ v] at h4
    exact mul_left_cancel₀ hc0 h4
  refine ⟨AddEquiv.ofBijective F0 ⟨hinj, hsurj⟩, hF0, ?_⟩
  funext v
  show E (e - e (Fin.last r₀) • e) v + e (Fin.last r₀) = 1
  simp [he]

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
