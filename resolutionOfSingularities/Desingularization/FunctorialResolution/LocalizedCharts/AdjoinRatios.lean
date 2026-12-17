import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
universe u

namespace Desingularization.FunctorialResolution.LocalizedCharts

open Desingularization.FunctorialResolution.NormalizedBlowupCharts

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable def adjoinInverse (R : Subalgebra A K) (t : K) : Subalgebra A K := Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})

noncomputable abbrev adjoinRatios (X G : Set K) (g : K) : Subalgebra A K := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)

lemma subset_integralClosure_adjoinRatios {X G : Set K} {g : K} : X ⊆ (relIntegralClosure (adjoinRatios X G g) : Subalgebra A K) := by
  intro x hx
  exact le_relIntegralClosure _ (Algebra.subset_adjoin (Or.inl hx))

lemma ratio_mem_integralClosure_adjoinRatios {X G : Set K} {g n : K} (hn : n ∈ G) : n * Ring.inverse g ∈ (relIntegralClosure (adjoinRatios X G g) : Subalgebra A K) := by
  exact le_relIntegralClosure _ (Algebra.subset_adjoin (Or.inr ⟨n, hn, rfl⟩))

lemma le_adjoinInverse (R : Subalgebra A K) (t : K) : R ≤ adjoinInverse R t := by
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

lemma inverse_mem_adjoinInverse (R : Subalgebra A K) (t : K) : Ring.inverse t ∈ adjoinInverse R t := by
  exact Algebra.subset_adjoin (Or.inr rfl)

lemma adjoinInverse_le {R S : Subalgebra A K} {t : K} (hRS : R ≤ S) (ht : Ring.inverse t ∈ S) : adjoinInverse R t ≤ S := by
  exact Algebra.adjoin_le (Set.union_subset hRS (Set.singleton_subset_iff.mpr ht))

lemma mem_adjoinInverse_iff {R : Subalgebra A K} {t : K} (ht : t ∈ R) (hu : IsUnit t) {x : K} :
    x ∈ adjoinInverse R t ↔ ∃ n : ℕ, t ^ n * x ∈ R := by
  constructor
  · intro hx
    have hinv : Ring.inverse t ∈ awaySubalgebra R ht :=
      (mem_awaySubalgebra ht).mpr ⟨1, by rw [pow_one, Ring.mul_inverse_cancel t hu]; exact one_mem R⟩
    exact (mem_awaySubalgebra ht).mp (adjoinInverse_le (le_awaySubalgebra R ht) hinv hx)
  · rintro ⟨n, hn⟩
    have hpow : Ring.inverse t ^ n * t ^ n = 1 := by
      rw [← mul_pow, Ring.inverse_mul_cancel t hu, one_pow]
    have hx : x = Ring.inverse t ^ n * (t ^ n * x) := by
      rw [← mul_assoc, hpow, one_mul]
    rw [hx]
    exact mul_mem (pow_mem (inverse_mem_adjoinInverse R t) n) (le_adjoinInverse R t hn)

lemma integralClosure_le_of_le_integralClosure {D E : Subalgebra A K} (h : D ≤ relIntegralClosure E) : relIntegralClosure D ≤ relIntegralClosure E := by
  intro x hx
  exact mem_relIntegralClosure_of_isIntegral (fun y hy => h hy) (mem_relIntegralClosure.mp hx)

lemma adjoinInverse_integralClosure {D : Subalgebra A K} {t : K} (ht : t ∈ relIntegralClosure D) (hu : IsUnit t) : adjoinInverse (relIntegralClosure D) t = relIntegralClosure (adjoinInverse D t) := by
  apply le_antisymm
  · exact adjoinInverse_le
      (integralClosure_le_of_le_integralClosure ((le_adjoinInverse D t).trans (le_relIntegralClosure _)))
      (le_relIntegralClosure _ (inverse_mem_adjoinInverse D t))
  · intro x hx
    rw [mem_adjoinInverse_iff ht hu]
    have hD : D ≤ adjoinInverse (relIntegralClosure D) t :=
      (le_relIntegralClosure D).trans (le_adjoinInverse _ t)
    obtain ⟨N, hN⟩ := exists_pow_mul_isIntegral (relIntegralClosure D) (adjoinInverse D t) ht
      (fun y hy => (mem_adjoinInverse_iff ht hu).mp
        (adjoinInverse_le hD (inverse_mem_adjoinInverse _ t) hy))
      (mem_relIntegralClosure.mp hx)
    exact ⟨N, mem_relIntegralClosure_of_isIntegral (E := relIntegralClosure D) (fun y hy => hy) hN⟩

lemma mul_inverse_mem_of_mem_span (Y Y' : Subalgebra A K) (hYY' : Y ≤ Y') (G : Set K) {g : K}
    (hrat : ∀ n ∈ G, n * Ring.inverse g ∈ Y') {v : K} (hv : v ∈ Submodule.span Y G) :
    v * Ring.inverse g ∈ Y' := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hrat x hx
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    exact mul_mem (hYY' a.2) hx

lemma mem_span_of_le {Y B : Subalgebra A K} (h : Y ≤ B) {S : Set K} {v : K} (hv : v ∈ Submodule.span Y S) :
    v ∈ Submodule.span B S := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have e : a • x = (Subalgebra.inclusion h a) • x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

lemma eq_mul_ring_inverse {q v w : K} (hv : IsUnit v) (h : q * v = w) : q = w * Ring.inverse v := by
  rw [← h, mul_assoc, Ring.mul_inverse_cancel v hv, mul_one]

lemma ring_inverse_eq_of_mul_eq_one {x y : K} (h : y * x = 1) : Ring.inverse x = y := by
  have hu : IsUnit x := IsUnit.of_mul_eq_one y (by rw [mul_comm]; exact h)
  calc Ring.inverse x = y * x * Ring.inverse x := by rw [h, one_mul]
    _ = y := Ring.mul_inverse_cancel_right x y hu

lemma chart_localization_side {R₁ R₂ : Subalgebra A K} {G₁ G₂ : Set K} {t₁ t₂ g₁ g₂ : K} (ht₂ : t₂ ∈ R₂)
    (hu₁ : IsUnit t₁) (hu₂ : IsUnit t₂) (hg₁ : IsUnit g₁) (hg₂ : IsUnit g₂) (hB : adjoinInverse R₁ t₁ = adjoinInverse R₂ t₂)
    (h12 : ∀ n ∈ G₁, n ∈ Submodule.span (adjoinInverse R₂ t₂) G₂) (a b : ℕ)
    (hv₀ : t₂ ^ b * (g₁ * Ring.inverse g₂) ∈ relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) G₂ g₂)) :
    adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) G₁ g₁)) (t₁ * (t₁ ^ a * (g₂ * Ring.inverse g₁))) ≤
      adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) G₂ g₂)) (t₂ * (t₂ ^ b * (g₁ * Ring.inverse g₂))) := by
  set s : K := t₂ * (t₂ ^ b * (g₁ * Ring.inverse g₂)) with hs_def
  set C₂ := relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) G₂ g₂) with hC₂
  have hig₂ : IsUnit (Ring.inverse g₂) :=
    IsUnit.of_mul_eq_one g₂ (Ring.inverse_mul_cancel g₂ hg₂)
  have hs : IsUnit s := hu₂.mul ((hu₂.pow b).mul (hg₁.mul hig₂))
  have hR₂C : (R₂ : Set K) ⊆ (C₂ : Set K) := subset_integralClosure_adjoinRatios (A := A)
  have ht₂C : t₂ ∈ C₂ := hR₂C ht₂
  have hsC : s ∈ C₂ := mul_mem ht₂C hv₀
  have hCY : C₂ ≤ adjoinInverse C₂ s := le_adjoinInverse C₂ s
  have his : Ring.inverse s ∈ adjoinInverse C₂ s := inverse_mem_adjoinInverse C₂ s
  
  have hit₂ : Ring.inverse t₂ ∈ adjoinInverse C₂ s := by
    have e : Ring.inverse t₂ = t₂ ^ b * (g₁ * Ring.inverse g₂) * Ring.inverse s := by
      apply ring_inverse_eq_of_mul_eq_one
      rw [mul_comm _ (Ring.inverse s), mul_assoc, mul_comm _ t₂, ← hs_def, Ring.inverse_mul_cancel s hs]
    rw [e]
    exact mul_mem (hCY hv₀) his
  
  have hq : g₂ * Ring.inverse g₁ ∈ adjoinInverse C₂ s := by
    have e : g₂ * Ring.inverse g₁ = t₂ ^ (b + 1) * Ring.inverse s := by
      apply eq_mul_ring_inverse hs
      have e₁ := Ring.mul_inverse_cancel g₁ hg₁
      have e₂ := Ring.mul_inverse_cancel g₂ hg₂
      rw [hs_def]
      linear_combination (t₂ ^ (b + 1) * (g₂ * Ring.inverse g₂)) * e₁ + t₂ ^ (b + 1) * e₂
    rw [e]
    exact mul_mem (hCY (pow_mem ht₂C _)) his
  
  have hBY : adjoinInverse R₂ t₂ ≤ adjoinInverse C₂ s :=
    adjoinInverse_le (fun x hx => hCY (hR₂C hx)) hit₂
  have hR₁Y : R₁ ≤ adjoinInverse C₂ s := by
    intro x hx
    apply hBY
    rw [← hB]
    exact le_adjoinInverse R₁ t₁ hx
  have hit₁ : Ring.inverse t₁ ∈ adjoinInverse C₂ s := by
    apply hBY
    rw [← hB]
    exact inverse_mem_adjoinInverse R₁ t₁
  
  have hYcl : adjoinInverse C₂ s =
      relIntegralClosure (adjoinInverse (adjoinRatios (A := A) (R₂ : Set K) G₂ g₂) s) :=
    adjoinInverse_integralClosure hsC hs
  have hC₁ : relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) G₁ g₁) ≤ adjoinInverse C₂ s := by
    rw [hYcl]
    apply integralClosure_le_of_le_integralClosure
    rw [← hYcl]
    apply Algebra.adjoin_le
    apply Set.union_subset
    · exact fun x hx => hR₁Y hx
    · rintro _ ⟨n, hn, rfl⟩
      apply mul_inverse_mem_of_mem_span (adjoinInverse R₂ t₂) _ hBY G₂ _ (h12 n hn)
      intro m hm
      have hm₂ : m * Ring.inverse g₂ ∈ adjoinInverse C₂ s :=
        hCY (ratio_mem_integralClosure_adjoinRatios (A := A) hm)
      have e : m * Ring.inverse g₁ = m * Ring.inverse g₂ * (g₂ * Ring.inverse g₁) := by
        have e₂ := Ring.inverse_mul_cancel g₂ hg₂
        linear_combination (-(m * Ring.inverse g₁)) * e₂
      rw [e]
      exact mul_mem hm₂ hq
  
  have hinv : Ring.inverse (t₁ * (t₁ ^ a * (g₂ * Ring.inverse g₁))) ∈ adjoinInverse C₂ s := by
    have e : Ring.inverse (t₁ * (t₁ ^ a * (g₂ * Ring.inverse g₁))) =
        Ring.inverse t₁ ^ (a + 1) * (t₂ ^ b * (g₁ * Ring.inverse g₂) * Ring.inverse t₂ ^ b) := by
      apply ring_inverse_eq_of_mul_eq_one
      have h1 : Ring.inverse t₁ ^ (a + 1) * t₁ ^ (a + 1) = 1 := by
        rw [← mul_pow, Ring.inverse_mul_cancel t₁ hu₁, one_pow]
      have h2 : Ring.inverse t₂ ^ b * t₂ ^ b = 1 := by
        rw [← mul_pow, Ring.inverse_mul_cancel t₂ hu₂, one_pow]
      have e₁ := Ring.mul_inverse_cancel g₁ hg₁
      have e₂ := Ring.mul_inverse_cancel g₂ hg₂
      linear_combination
        (Ring.inverse t₂ ^ b * t₂ ^ b * (g₁ * Ring.inverse g₁) * (g₂ * Ring.inverse g₂)) * h1 +
        ((g₁ * Ring.inverse g₁) * (g₂ * Ring.inverse g₂)) * h2 +
        (g₂ * Ring.inverse g₂) * e₁ + e₂
    rw [e]
    exact mul_mem (pow_mem hit₁ _) (mul_mem (hCY hv₀) (pow_mem hit₂ _))
  exact adjoinInverse_le hC₁ hinv

theorem exists_chart_localization_mem {R₁ R₂ : Subalgebra A K} {G₁ G₂ : Set K} {t₁ t₂ g₁ g₂ : K} (ht₁ : t₁ ∈ R₁) (ht₂ : t₂ ∈ R₂)
    (hu₁ : IsUnit t₁) (hu₂ : IsUnit t₂) (hg₁ : IsUnit g₁) (hg₂ : IsUnit g₂) (hB : adjoinInverse R₁ t₁ = adjoinInverse R₂ t₂)
    (h12 : ∀ n ∈ G₁, n ∈ Submodule.span (adjoinInverse R₂ t₂) G₂) (h21 : ∀ n ∈ G₂, n ∈ Submodule.span (adjoinInverse R₁ t₁) G₁)
    (a b : ℕ) (hu₀ : t₁ ^ a * (g₂ * Ring.inverse g₁) ∈ relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) G₁ g₁))
    (hv₀ : t₂ ^ b * (g₁ * Ring.inverse g₂) ∈ relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) G₂ g₂)) :
    adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₁ : Set K) G₁ g₁)) (t₁ * (t₁ ^ a * (g₂ * Ring.inverse g₁))) =
      adjoinInverse (relIntegralClosure (adjoinRatios (A := A) (R₂ : Set K) G₂ g₂)) (t₂ * (t₂ ^ b * (g₁ * Ring.inverse g₂))) := by
  exact le_antisymm
    (chart_localization_side ht₂ hu₁ hu₂ hg₁ hg₂ hB h12 a b hv₀)
    (chart_localization_side ht₁ hu₂ hu₁ hg₂ hg₁ hB.symm h21 b a hu₀)

end Desingularization.FunctorialResolution.LocalizedCharts
