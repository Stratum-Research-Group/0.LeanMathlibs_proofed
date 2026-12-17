import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseHomogeneousPart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ}

theorem localizationAt_mem_spec_of_le {A B : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) (hAB : A ≤ B) (hB : B ≤ localizationAt A P) :
    localizationAt A P ∈ spec B := by
  have frac : ∀ x : K, x ∈ localizationAt A P → ∃ a b : A, b ∉ P ∧ x * b = a := fun x hx => by
    obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hP).1 hx
    exact ⟨a, b, hb, by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]⟩
  let Q : Ideal B :=
    { carrier := {b | ∃ a s : A, a ∈ P ∧ s ∉ P ∧ (b : K) * s = a}
      add_mem' := by
        rintro b₁ b₂ ⟨a₁, s₁, ha₁, hs₁, e₁⟩ ⟨a₂, s₂, ha₂, hs₂, e₂⟩
        refine ⟨a₁ * s₂ + a₂ * s₁, s₁ * s₂, P.add_mem (P.mul_mem_right _ ha₁) (P.mul_mem_right _ ha₂),
          fun h => (hP.mem_or_mem h).elim hs₁ hs₂, ?_⟩
        push_cast
        linear_combination (s₂ : K) * e₁ + (s₁ : K) * e₂
      zero_mem' := ⟨0, 1, P.zero_mem, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simp⟩
      smul_mem' := by
        rintro c b ⟨a, s, ha, hs, e⟩
        obtain ⟨a', t', ht', e'⟩ := frac c (hB c.2)
        refine ⟨a * a', s * t', P.mul_mem_right _ ha, fun h => (hP.mem_or_mem h).elim hs ht', ?_⟩
        show (c : K) * b * (s * t' : A) = (a * a' : A)
        push_cast
        linear_combination (b : K) * (s : K) * e' + (a' : K) * e }
  have hQ : Q.IsPrime := by
    refine ⟨fun htop => ?_, fun {b₁ b₂} hb => ?_⟩
    · obtain ⟨a, s, ha, hs, e⟩ := (Q.eq_top_iff_one.1 htop)
      exact hs (by rw [show s = a from Subtype.ext (by simpa using e)]; exact ha)
    · obtain ⟨a, s, ha, hs, e⟩ := hb
      obtain ⟨a₁, t₁, ht₁, e₁⟩ := frac b₁ (hB b₁.2)
      obtain ⟨a₂, t₂, ht₂, e₂⟩ := frac b₂ (hB b₂.2)
      have hprod : a₁ * a₂ * s = a * t₁ * t₂ := Subtype.ext (by
        push_cast
        rw [← e₁, ← e₂, ← e]; push_cast; ring)
      have hm : a₁ * a₂ * s ∈ P := by rw [hprod]; exact P.mul_mem_right _ (P.mul_mem_right _ ha)
      rcases hP.mem_or_mem hm with h12 | h
      · rcases hP.mem_or_mem h12 with h1 | h2
        · exact Or.inl ⟨a₁, t₁, h1, ht₁, e₁⟩
        · exact Or.inr ⟨a₂, t₂, h2, ht₂, e₂⟩
      · exact absurd h hs
  refine ⟨Q, hQ, le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · rintro x (hx | ⟨b, hb, rfl⟩)
    · exact le_localizationAt B Q (hAB hx)
    · have hbQ : (⟨(b : K), hAB b.2⟩ : B) ∉ Q := by
        rintro ⟨a, s, ha, hs, e⟩
        have : b * s = a := Subtype.ext e
        rcases hP.mem_or_mem (show b * s ∈ P by rw [this]; exact ha) with h | h
        · exact hb h
        · exact hs h
      exact inv_mem_localizationAt hbQ
  · rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hB hx
    · obtain ⟨a, s, hs, e⟩ := frac b (hB b.2)
      have haP : a ∉ P := fun ha => hb ⟨a, s, ha, hs, e⟩
      have hs0 := coe_ne_zero_of_not_mem hs
      have ha0 := coe_ne_zero_of_not_mem haP
      have : (b : K)⁻¹ = s * (a : K)⁻¹ := by
        rw [← e]; field_simp
      rw [this]; exact mul_mem (le_localizationAt A P s.2) (inv_mem_localizationAt haP)

def IsHomogeneousOutside (G : TorusGrading Λ K j) (A : Subalgebra Λ K) (P : Ideal A) (s : K) : Prop :=
  ∃ hs : s ∈ A, (⟨s, hs⟩ : A) ∉ P ∧ ∃ l, s ∈ G.pc l

theorem IsHomogeneousOutside.ne_zero {G : TorusGrading Λ K j} {A : Subalgebra Λ K} {P : Ideal A} {s : K} (h : IsHomogeneousOutside G A P s) : s ≠ 0 :=
  HomogeneousOutside.coe_ne_zero_of_not_mem h.2.1

theorem IsHomogeneousOutside.inv_mem_localizationAt {G : TorusGrading Λ K j} {A : Subalgebra Λ K} {P : Ideal A} {s : K} (h : IsHomogeneousOutside G A P s) :
    s⁻¹ ∈ localizationAt A P := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside.inv_mem_localizationAt h.2.1

theorem isHomogeneousOutside_one {G : TorusGrading Λ K j} {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) : IsHomogeneousOutside G A P 1 :=
  ⟨one_mem _, (Ideal.ne_top_iff_one P).1 hP.ne_top, 0, G.one⟩

theorem IsHomogeneousOutside.mul {G : TorusGrading Λ K j} {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) {s t : K}
    (hs : IsHomogeneousOutside G A P s) (ht : IsHomogeneousOutside G A P t) : IsHomogeneousOutside G A P (s * t) := by
  obtain ⟨hsA, hsP, l, hl⟩ := hs
  obtain ⟨htA, htP, l', hl'⟩ := ht
  refine ⟨mul_mem hsA htA, fun h => ?_, l + l', G.mul _ _ _ _ hl hl'⟩
  have : (⟨s * t, mul_mem hsA htA⟩ : A) = ⟨s, hsA⟩ * ⟨t, htA⟩ := rfl
  rw [this] at h
  exact (hP.mem_or_mem h).elim hsP htP

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside
