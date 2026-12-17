import Desingularization.WeakFactorization.Fans.LatticeMultiplicity
import Desingularization.WeakFactorization.Fans.MultiplicityReplacementFormula
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem primitive_zero {k : ℕ} : primitivePart (0 : Fin k → ℤ) = 0 := by
  funext i
  simp [primitivePart]

private lemma toRatVec_primitivePart_eq_smul {k : ℕ} (v : Fin k → ℤ) :
    toRatVec (primitivePart v) = (((Finset.univ.gcd v : ℤ) : ℚ))⁻¹ • toRatVec v := by
  funext i
  simp only [toRatVec, primitivePart, Pi.smul_apply, smul_eq_mul]
  by_cases hg : Finset.univ.gcd v = 0
  · have hvi : v i = 0 := Finset.gcd_eq_zero_iff.mp hg i (Finset.mem_univ i)
    simp [hg, hvi]
  · rw [Int.cast_div (Finset.gcd_dvd (Finset.mem_univ i)) (by exact_mod_cast hg), div_eq_inv_mul]

private lemma projRat_toRatVec_eq (u : Fin (m + 1) → ℤ) : projRat (toRatVec u) = toRatVec (projInt u) := rfl

private lemma projRat_toRatVec_eq_zero_of_gcd {u : Fin (m + 1) → ℤ} (h : Finset.univ.gcd (projInt u) = 0) :
    projRat (toRatVec u) = 0 := by
  funext i
  have hi : projInt u i = 0 := Finset.gcd_eq_zero_iff.mp h i (Finset.mem_univ i)
  change ((projInt u i : ℤ) : ℚ) = 0
  rw [hi, Int.cast_zero]

private lemma toRatVec_primitivePart_projInt (u : Fin (m + 1) → ℤ) :
    toRatVec (primitivePart (projInt u)) = ((Finset.univ.gcd (projInt u) : ℤ) : ℚ)⁻¹ • projRat (toRatVec u) := by
  rw [projRat_toRatVec_eq]
  exact toRatVec_primitivePart_eq_smul _

theorem projectionIndependent_iff_forall_sum_eq_zero {σ : Finset (Fin (m + 1) → ℤ)} :
    ProjectionIndependent σ ↔ ∀ c : (Fin (m + 1) → ℤ) → ℚ, ∑ u ∈ σ, c u • toRatVec (primitivePart (projInt u)) = 0 → ∀ u ∈ σ, c u = 0 := by
  have hli : ProjectionIndependent σ ↔ ∀ g : (Fin (m + 1) → ℤ) → ℚ,
      ∑ u ∈ σ, g u • projRat (toRatVec u) = 0 → ∀ u ∈ σ, g u = 0 :=
    linearIndepOn_finset_iff (v := fun u => projRat (toRatVec u)) (s := σ)
  rw [hli]
  obtain ⟨s, hs⟩ : ∃ s : (Fin (m + 1) → ℤ) → ℚ, ∀ u, s u = ((Finset.univ.gcd (projInt u) : ℤ) : ℚ)⁻¹ :=
    ⟨_, fun u => rfl⟩
  have hQ : ∀ u, toRatVec (primitivePart (projInt u)) = s u • projRat (toRatVec u) := fun u => by
    rw [hs u]; exact toRatVec_primitivePart_projInt u
  have hs0 : ∀ u, s u = 0 → projRat (toRatVec u) = 0 := by
    intro u hu
    apply projRat_toRatVec_eq_zero_of_gcd
    rw [hs u, inv_eq_zero, Int.cast_eq_zero] at hu
    exact hu
  simp only [hQ, smul_smul]
  constructor
  · intro H c hc u hu
    rcases mul_eq_zero.mp (H (fun u => c u * s u) hc u hu) with h | h
    · exact h
    · exfalso
      have h1 := H (fun w => if w = u then 1 else 0) (by
        rw [Finset.sum_eq_single u]
        · simp [hs0 u h]
        · intro b _ hb; simp [hb]
        · intro h'; exact absurd hu h') u hu
      simp at h1
  · intro H g hg u hu
    have hsne : ∀ w ∈ σ, s w ≠ 0 := by
      intro w hw hsw
      have h1 := H (fun v => if v = w then 1 else 0) (by
        rw [Finset.sum_eq_single w]
        · simp [hsw]
        · intro b _ hb; simp [hb]
        · intro h'; exact absurd hw h') w hw
      simp at h1
    have h1 := H (fun w => g w / s w) (by
      rw [← hg]
      apply Finset.sum_congr rfl
      intro w hw
      simp only [div_mul_cancel₀ _ (hsne w hw)]) u hu
    rcases div_eq_zero_iff.mp h1 with h | h
    · exact h
    · exact absurd h (hsne u hu)

theorem exists_int_of_cast_eq_smul_primitive {k : ℕ} {p x : Fin k → ℤ} (hp : IsPrimitive p) {l : ℚ} (h : toRatVec x = l • toRatVec p) :
    ∃ n : ℤ, l = n := by
  have hnum : ∀ i, x i * (l.den : ℤ) = l.num * p i := by
    intro i
    have hi := congrFun h i
    simp only [toRatVec, Pi.smul_apply, smul_eq_mul] at hi
    have h' : ((x i * (l.den : ℤ) : ℤ) : ℚ) = ((l.num * p i : ℤ) : ℚ) := by
      push_cast
      rw [hi, ← Rat.mul_den_eq_num]
      ring
    exact_mod_cast h'
  have hcop : Int.gcd (l.den : ℤ) l.num = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]
    exact (Rat.reduced l).symm
  have hdvd : ∀ i ∈ (Finset.univ : Finset (Fin k)), (l.den : ℤ) ∣ p i := by
    intro i _
    apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := l.num) _ hcop
    exact ⟨x i, by rw [← hnum i]; ring⟩
  have hp' : Finset.univ.gcd p = 1 := hp
  have h1 : (l.den : ℤ) ∣ 1 := by
    have := Finset.dvd_gcd hdvd
    rwa [hp'] at this
  have hden : l.den = 1 := by
    have := Int.eq_one_of_dvd_one (by positivity) h1
    exact_mod_cast this
  exact ⟨l.num, (Rat.coe_int_num_of_den_eq_one hden).symm⟩

theorem projection_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Fin (m + 1) → ℚ) :
    projRat (∑ i ∈ s, f i) = ∑ i ∈ s, projRat (f i) := by
  funext j
  simp [projRat, Finset.sum_apply]

theorem eq_smul_vertical_of_projection_eq_zero {x : Fin (m + 1) → ℚ} (h : projRat x = 0) : x = x (Fin.last m) • vertical := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · have hj : x j.castSucc = 0 := congrFun h j
    simp [vertical, Fin.castSucc_ne_last, hj]
  · simp [vertical]

private lemma gcd_projInt_inv_ne_zero {u : Fin (m + 1) → ℤ} (hu : projInt u ≠ 0) :
    ((Finset.univ.gcd (projInt u) : ℤ) : ℚ)⁻¹ ≠ 0 :=
  inv_ne_zero (Int.cast_ne_zero.mpr fun h =>
    hu (funext fun i => Finset.gcd_eq_zero_iff.mp h i (Finset.mem_univ i)))

private lemma sum_primitive_eq_projRat (ζ : Finset (Fin (m + 1) → ℤ)) (R : (Fin (m + 1) → ℤ) → ℚ) :
    ∑ w ∈ ζ, R w • toRatVec (primitivePart (projInt w)) =
      projRat (∑ w ∈ ζ, (R w * ((Finset.univ.gcd (projInt w) : ℤ) : ℚ)⁻¹) • toRatVec w) := by
  rw [projection_finset_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [toRatVec_primitivePart_projInt, smul_smul]
  funext i
  simp [projRat]

theorem projectedRelation_unique {ζ : Finset (Fin (m + 1) → ℤ)}
    (hζ : LinearIndependent ℚ (fun v : (ζ : Set (Fin (m + 1) → ℤ)) => toRatVec (v : Fin (m + 1) → ℤ)))
    (hpr : ∀ w ∈ ζ, projInt w ≠ 0) {R c : (Fin (m + 1) → ℤ) → ℚ}
    (hR : ∑ w ∈ ζ, R w • toRatVec (primitivePart (projInt w)) = 0) (hc : ∑ w ∈ ζ, c w • toRatVec (primitivePart (projInt w)) = 0)
    {w₀ : Fin (m + 1) → ℤ} (hw₀ : w₀ ∈ ζ) (hRw₀ : R w₀ ≠ 0) : ∃ l : ℚ, ∀ w ∈ ζ, c w = l * R w := by
  have hli := (linearIndepOn_finset_iff (v := toRatVec) (s := ζ)).mp hζ
  obtain ⟨s, hs⟩ : ∃ s : (Fin (m + 1) → ℤ) → ℚ, ∀ w, s w = ((Finset.univ.gcd (projInt w) : ℤ) : ℚ)⁻¹ :=
    ⟨_, fun w => rfl⟩
  have hsne : ∀ w ∈ ζ, s w ≠ 0 := fun w hw => by rw [hs w]; exact gcd_projInt_inv_ne_zero (hpr w hw)
  rw [sum_primitive_eq_projRat] at hR hc
  simp only [← hs] at hR hc
  obtain ⟨α, hα⟩ : ∃ α : ℚ, ∑ w ∈ ζ, (R w * s w) • toRatVec w = α • vertical :=
    ⟨_, eq_smul_vertical_of_projection_eq_zero hR⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℚ, ∑ w ∈ ζ, (c w * s w) • toRatVec w = β • vertical :=
    ⟨_, eq_smul_vertical_of_projection_eq_zero hc⟩
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hα
    exact mul_ne_zero hRw₀ (hsne w₀ hw₀) (hli _ hα w₀ hw₀)
  refine ⟨β / α, fun w hw => ?_⟩
  have e : ∀ v, ((c v - β / α * R v) * s v) • toRatVec v =
      (c v * s v) • toRatVec v - (β / α) • ((R v * s v) • toRatVec v) := by
    intro v
    rw [smul_smul, ← sub_smul]
    congr 1
    ring
  have key : ∑ v ∈ ζ, ((c v - β / α * R v) * s v) • toRatVec v = 0 := by
    rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_sub_distrib, ← Finset.smul_sum, hα, hβ,
      smul_smul, div_mul_cancel₀ _ hα0, sub_self]
  have h2 : c w - β / α * R w = 0 := (mul_eq_zero.mp (hli _ key w hw)).resolve_right (hsne w hw)
  exact sub_eq_zero.mp h2

theorem projectionIndependent_erase_of_relation {ζ : Finset (Fin (m + 1) → ℤ)}
    (hζ : LinearIndependent ℚ (fun v : (ζ : Set (Fin (m + 1) → ℤ)) => toRatVec (v : Fin (m + 1) → ℤ)))
    (hpr : ∀ w ∈ ζ, projInt w ≠ 0) {R : (Fin (m + 1) → ℤ) → ℚ}
    (hR : ∑ w ∈ ζ, R w • toRatVec (primitivePart (projInt w)) = 0) {w : Fin (m + 1) → ℤ} (hw : w ∈ ζ) (hRw : R w ≠ 0) :
    ProjectionIndependent (ζ.erase w) := by
  rw [projectionIndependent_iff_forall_sum_eq_zero]
  intro c hc u hu
  obtain ⟨c', hc'⟩ : ∃ c' : (Fin (m + 1) → ℤ) → ℚ, ∀ v, c' v = if v = w then 0 else c v := ⟨_, fun v => rfl⟩
  have hsum : ∑ v ∈ ζ, c' v • toRatVec (primitivePart (projInt v)) = 0 := by
    rw [← Finset.add_sum_erase ζ _ hw, hc' w, if_pos rfl, zero_smul, zero_add, ← hc]
    apply Finset.sum_congr rfl
    intro v hv
    rw [hc' v, if_neg (Finset.ne_of_mem_erase hv)]
  obtain ⟨l, hl⟩ := projectedRelation_unique hζ hpr hR hsum hw hRw
  have hl0 : l = 0 := by
    have h1 := hl w hw
    rw [hc' w, if_pos rfl] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hRw
  have h1 := hl u (Finset.mem_of_mem_erase hu)
  rw [hc' u, if_neg (Finset.ne_of_mem_erase hu), hl0, zero_mul] at h1
  exact h1

theorem exists_erase_projectionIndependent {ζ γ : Finset (Fin (m + 1) → ℤ)}
    (hζ : LinearIndependent ℚ (fun v : (ζ : Set (Fin (m + 1) → ℤ)) => toRatVec (v : Fin (m + 1) → ℤ)))
    (hpr : ∀ w ∈ ζ, projInt w ≠ 0) (hdep : ¬ ProjectionIndependent ζ) (hγ : γ ⊆ ζ) (hγi : ProjectionIndependent γ) :
    ∃ w ∈ ζ, w ∉ γ ∧ ProjectionIndependent (ζ.erase w) := by
  rw [projectionIndependent_iff_forall_sum_eq_zero] at hdep
  rw [projectionIndependent_iff_forall_sum_eq_zero] at hγi
  push Not at hdep
  obtain ⟨R, hR, w₁, hw₁, hRw₁⟩ := hdep
  by_contra hcon
  push Not at hcon
  have hsub : ∀ w ∈ ζ, R w ≠ 0 → w ∈ γ := by
    intro w hw hRw
    by_contra hwγ
    exact hcon w hw hwγ (projectionIndependent_erase_of_relation hζ hpr hR hw hRw)
  have hRγ : ∑ w ∈ γ, R w • toRatVec (primitivePart (projInt w)) = 0 := by
    refine (Finset.sum_subset hγ ?_).trans hR
    intro w hw hwγ
    have h0 : R w = 0 := by
      by_contra h
      exact hwγ (hsub w hw h)
    rw [h0, zero_smul]
  exact hRw₁ (hγi R hRγ w₁ (hsub w₁ hw₁ hRw₁))

theorem projectionIndependent_insert_erase_of_coeff_ne_zero {γ : Finset (Fin (m + 1) → ℤ)} {b x : Fin (m + 1) → ℤ} {e : (Fin (m + 1) → ℤ) → ℚ}
    (hγ : ProjectionIndependent γ) (hb : b ∈ γ) (hx : toRatVec (primitivePart (projInt x)) = ∑ w ∈ γ, e w • toRatVec (primitivePart (projInt w)))
    (heb : e b ≠ 0) : ProjectionIndependent (insert x (γ.erase b)) := by
  have hγ' := projectionIndependent_iff_forall_sum_eq_zero.mp hγ
  rw [projectionIndependent_iff_forall_sum_eq_zero]
  by_cases hxγ : x ∈ γ.erase b
  · exfalso
    have hxγ' : x ∈ γ := Finset.mem_of_mem_erase hxγ
    obtain ⟨d, hd⟩ : ∃ d : (Fin (m + 1) → ℤ) → ℚ, ∀ w, d w = e w - if w = x then 1 else 0 :=
      ⟨_, fun w => rfl⟩
    have hsum : ∑ w ∈ γ, d w • toRatVec (primitivePart (projInt w)) = 0 := by
      simp only [hd, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', hxγ', ↓reduceIte, ← hx, sub_self]
    have h1 := hγ' d hsum b hb
    rw [hd, if_neg (Finset.ne_of_mem_erase hxγ).symm, sub_zero] at h1
    exact heb h1
  · intro c hc u hu
    rw [Finset.sum_insert hxγ] at hc
    obtain ⟨d, hd⟩ : ∃ d : (Fin (m + 1) → ℤ) → ℚ, ∀ w, d w = c x * e w + if w = b then 0 else c w :=
      ⟨_, fun w => rfl⟩
    have h2 : ∑ w ∈ γ, (if w = b then 0 else c w) • toRatVec (primitivePart (projInt w)) =
        ∑ w ∈ γ.erase b, c w • toRatVec (primitivePart (projInt w)) := by
      rw [← Finset.add_sum_erase γ _ hb, if_pos rfl, zero_smul, zero_add]
      apply Finset.sum_congr rfl
      intro w hw
      rw [if_neg (Finset.ne_of_mem_erase hw)]
    have h1 : ∑ w ∈ γ, (c x * e w) • toRatVec (primitivePart (projInt w)) =
        c x • toRatVec (primitivePart (projInt x)) := by
      rw [hx, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [mul_smul]
    have hsum : ∑ w ∈ γ, d w • toRatVec (primitivePart (projInt w)) = 0 := by
      simp only [hd, add_smul, Finset.sum_add_distrib]
      rw [h1, h2]
      exact hc
    have hd0 := hγ' d hsum
    have hcx : c x = 0 := by
      have h3 := hd0 b hb
      rw [hd, if_pos rfl, add_zero] at h3
      exact (mul_eq_zero.mp h3).resolve_right heb
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hcx
    · have h3 := hd0 u (Finset.mem_of_mem_erase hu')
      rw [hd, if_neg (Finset.ne_of_mem_erase hu'), hcx, zero_mul, zero_add] at h3
      exact h3

theorem sum_eq_sum_ite_of_subset {τ κ : Finset (Fin (m + 1) → ℤ)} (h : τ ⊆ κ) (f : (Fin (m + 1) → ℤ) → ℚ)
    (X : (Fin (m + 1) → ℤ) → Fin m → ℚ) :
    ∑ w ∈ τ, f w • X w = ∑ w ∈ κ, (if w ∈ τ then f w else 0) • X w := by
  calc ∑ w ∈ τ, f w • X w = ∑ w ∈ τ, (if w ∈ τ then f w else 0) • X w :=
        Finset.sum_congr rfl (fun w hw => by rw [if_pos hw])
    _ = ∑ w ∈ κ, (if w ∈ τ then f w else 0) • X w :=
        Finset.sum_subset h (fun w _ hw => by rw [if_neg hw, zero_smul])

end Desingularization.WeakFactorization.Fans
