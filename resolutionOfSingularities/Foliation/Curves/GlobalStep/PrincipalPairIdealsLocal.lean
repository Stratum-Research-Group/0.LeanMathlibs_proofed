import Foliation.Curves.GlobalStep.MirrorStageData
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.Curves.GlobalStep.IdealExtensionToModel
import Foliation.Curves.GlobalStep.InvertibleIdealsInvariant

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isUnitIn_of_le_of_isUnitIn {R R' : Subalgebra k K} (h : R ≤ R') {f : K} (hf : IsUnitIn R f) : IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem isUnitIn_mul_of_isUnitIn' {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv_of_isUnitIn {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_of_pow_of_normal {R : Subalgebra k K} (hN : IsNormal R) {x : K} {m : ℕ} (hm : 0 < m) (h : IsUnitIn R (x ^ m)) :
    IsUnitIn R x := by
  have hx : x ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_pow hm.ne'])
  refine ⟨Seeing.mem_of_pow_mem_of_normal hN hm h.1, hx, Seeing.mem_of_pow_mem_of_normal hN hm ?_⟩
  rw [inv_pow]; exact h.2.2

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {c x : K} (hc : c ∈ R) (hx : x ∈ S) :
    c * x ∈ spanIn R S := by
  have h := Submodule.smul_mem (Submodule.span R S) (⟨c, hc⟩ : R) (Submodule.subset_span hx)
  rwa [Subalgebra.smul_def] at h

theorem mem_or_inv_mem_of_spanIn_pair_principal {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {a v e : K} (ha : a ≠ 0)
    (h : spanIn R {a, a * v} = spanIn R {e}) : v ∈ R ∨ v⁻¹ ∈ R := by
  have h1 : a ∈ spanIn R {e} := h ▸ Submodule.subset_span (by simp)
  have h2 : a * v ∈ spanIn R {e} := h ▸ Submodule.subset_span (by simp)
  have h3 : e ∈ spanIn R {a, a * v} := h ▸ Submodule.subset_span (by simp)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h2
  obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 h3
  rw [Subalgebra.smul_def, smul_eq_mul] at hr hs
  rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul] at hpq
  have he : e ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact ha hr.symm
  have hr0 : (r : K) ≠ 0 := by intro h0; rw [h0, zero_mul] at hr; exact ha hr.symm
  have hv : (r : K) * v = s := by
    apply mul_right_cancel₀ he
    linear_combination v * hr - hs
  have hsum : (p : K) * r + q * s = 1 := by
    apply mul_right_cancel₀ he
    linear_combination (p : K) * hr + (q : K) * hs + hpq
  have hvr : v = s * (r : K)⁻¹ := by rw [eq_mul_inv_iff_mul_eq₀ hr0]; linear_combination hv
  rcases hR ((p : K) * r) (R.mul_mem p.2 r.2) with hu | hu
  · left
    have hp0 : (p : K) ≠ 0 := by intro h0; apply hu.2.1; rw [h0, zero_mul]
    have : (r : K)⁻¹ = p * ((p : K) * r)⁻¹ := by field_simp
    rw [hvr, this]
    exact R.mul_mem s.2 (R.mul_mem p.2 hu.2.2)
  · right
    have h1' : 1 - (p : K) * r = q * s := by linear_combination (-1 : K) * hsum
    rw [h1'] at hu
    have hs0 : (s : K) ≠ 0 := by intro h0; apply hu.2.1; rw [h0, mul_zero]
    have hq0 : (q : K) ≠ 0 := by intro h0; apply hu.2.1; rw [h0, zero_mul]
    have : v⁻¹ = r * (q * ((q : K) * s)⁻¹) := by rw [hvr]; field_simp
    rw [this]
    exact R.mul_mem r.2 (R.mul_mem q.2 hu.2.2)

theorem spanIn_pair_mul_eq_left_of_mem {R : Subalgebra k K} {a u : K} (hu : u ∈ R) :
    spanIn R {a, a * u} = spanIn R {a} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · rw [mul_comm]; exact mul_mem_spanIn hu (by simp)
  · exact Submodule.span_mono (by simp)

theorem spanIn_pair_mul_eq_right_of_inv_mem {R : Subalgebra k K} {a u : K} (hu0 : u ≠ 0) (hu : u⁻¹ ∈ R) :
    spanIn R {a, a * u} = spanIn R {a * u} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rcases hx with h | h
    · rw [h]
      have e : a = u⁻¹ * (a * u) := by field_simp
      have key : u⁻¹ * (a * u) ∈ (Submodule.span R {a * u} : Set K) := mul_mem_spanIn hu (by simp)
      rwa [← e] at key
    · rw [Set.mem_singleton_iff] at h; rw [h]; exact Submodule.subset_span (by simp)
  · exact Submodule.span_mono (by simp)

theorem spanIn_pair_principal_of_unit_relation {R : Subalgebra k K} (hR : IsLocalSubalgebra R) (hN : IsNormal R) {a a' u v ε : K} {m m' : ℕ}
    (hm : 0 < m) (hm' : 0 < m') (hε : IsUnitIn R ε) (hrel : u ^ m' * v ^ m = ε) (ha' : a' ≠ 0)
    (hp : ∃ e, spanIn R {a', a' * v} = spanIn R {e}) : ∃ e, spanIn R {a, a * u} = spanIn R {e} := by
  obtain ⟨e, he⟩ := hp
  have hu0 : u ≠ 0 := by rintro rfl; apply hε.2.1; rw [← hrel, zero_pow hm'.ne', zero_mul]
  have hv0 : v ≠ 0 := by rintro rfl; apply hε.2.1; rw [← hrel, zero_pow hm.ne', mul_zero]
  rcases mem_or_inv_mem_of_spanIn_pair_principal hR ha' he with hv | hv
  · have h1 : u⁻¹ ^ m' = v ^ m * ε⁻¹ := by
      rw [← hrel, inv_pow]; field_simp
    have h2 : u⁻¹ ∈ R := Seeing.mem_of_pow_mem_of_normal hN hm' (by rw [h1]; exact R.mul_mem (R.pow_mem hv m) hε.2.2)
    exact ⟨a * u, spanIn_pair_mul_eq_right_of_inv_mem hu0 h2⟩
  · have h1 : u ^ m' = ε * v⁻¹ ^ m := by
      rw [← hrel, inv_pow]; field_simp
    have h2 : u ∈ R := Seeing.mem_of_pow_mem_of_normal hN hm' (by rw [h1]; exact R.mul_mem hε.1 (R.pow_mem hv m))
    exact ⟨a, spanIn_pair_mul_eq_left_of_mem h2⟩

theorem spanIn_deltaComparisonIdeal_eq_pow_pair {D : Derivation k K K} {X W : Model k K} {β J₀ J₁ : IdealSheaf k K} {V₀ V₁ : Model k K} {m C : ℕ}
    {R₂ R'' : Subalgebra k K} (hle : R₂ ≤ R'') {g : K} (hβ : pullback W β R₂ = spanIn R₂ {g})
    {R₀ R₁ : Subalgebra k K} (hR₀ : R₀ ∈ V₀) (hd₀ : Dominates R₂ R₀) (hR₁ : R₁ ∈ V₁) (hd₁ : Dominates R₂ R₁)
    (hu₀ : ∀ R ∈ V₀, Dominates R₂ R → R = R₀) (hu₁ : ∀ R ∈ V₁, Dominates R₂ R → R = R₁)
    {G₀ G₁ : K} (hG₀ : IsDeltaLocalEquation D X (normalizedBlowup W J₀) m R₀ G₀) (hG₁ : IsDeltaLocalEquation D X (normalizedBlowup W J₁) m R₁ G₁)
    (hE₀ : ∀ G, IsDeltaLocalEquation D X (normalizedBlowup W J₀) m R₀ G → IsUnitIn R₀ (G / G₀))
    (hE₁ : ∀ G, IsDeltaLocalEquation D X (normalizedBlowup W J₁) m R₁ G → IsUnitIn R₁ (G / G₁)) :
    spanIn R'' (deltaComparisonIdeal D X W β J₀ J₁ V₀ V₁ m C R₂) = spanIn R'' {g ^ C, g ^ C * (G₁ / G₀)} := by
  have hpow : powIdeal (pullback W β) C R₂ = spanIn R₂ {g ^ C} := IdealExtension.powIdeal_eq_spanIn_pow hβ C
  unfold deltaComparisonIdeal
  rw [FrameOfVariety.spanIn_spanIn_of_le hle]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨b, hb, R₀', hR₀', hd₀', R₁', hR₁', hd₁', G₀', G₁', hG₀', hG₁', hx⟩
    rw [hpow] at hb
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hb
    obtain rfl := hu₀ _ hR₀' hd₀'
    obtain rfl := hu₁ _ hR₁' hd₁'
    rw [Subalgebra.smul_def] at hx
    rcases hx with rfl | rfl
    · exact mul_mem_spanIn (hle r.2) (by simp)
    · have e₀ := hE₀ G₀' hG₀'
      have e₁ := hE₁ G₁' hG₁'
      have hG00 : G₀ ≠ 0 := hG₀.1
      have hG10 : G₁ ≠ 0 := hG₁.1
      have hG00' : G₀' ≠ 0 := hG₀'.1
      have : (r : K) * g ^ C * (G₁' / G₀') = ((r : K) * ((G₁' / G₁) * (G₀' / G₀)⁻¹)) * (g ^ C * (G₁ / G₀)) := by
        field_simp
      show (r : K) * g ^ C * (G₁' / G₀') ∈ (Submodule.span R'' {g ^ C, g ^ C * (G₁ / G₀)} : Set K)
      rw [this]
      refine mul_mem_spanIn (hle (R₂.mul_mem r.2 (R₂.mul_mem (hd₁.1 e₁.1) (hd₀.1 (isUnitIn_inv_of_isUnitIn e₀).1)))) (by simp)
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Submodule.subset_span ⟨g ^ C, hpow ▸ Submodule.subset_span rfl, R₀, hR₀, hd₀, R₁, hR₁, hd₁, G₀, G₁, hG₀,
        hG₁, Or.inl rfl⟩
    · exact Submodule.subset_span ⟨g ^ C, hpow ▸ Submodule.subset_span rfl, R₀, hR₀, hd₀, R₁, hR₁, hd₁, G₀, G₁, hG₀,
        hG₁, Or.inr rfl⟩

end

end

end Foliation.Curves.GlobalStep
