import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra vk.integer K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt {A : Subalgebra vk.integer K} {p : Ideal A} (b : A) (hb : b ∉ p) : (b : K)⁻¹ ∈ localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem coe_ne_zero_of_notMem {A : Subalgebra vk.integer K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]; exact p.zero_mem

theorem mem_localizationAt_iff {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = (a : K) / b := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  constructor
  · intro hx
    unfold localizationAt at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap c => exact ⟨algebraMap vk.integer A c, 1, h1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      rw [div_add_div _ _ (coe_ne_zero_of_notMem hb) (coe_ne_zero_of_notMem hb')]
      push_cast; ring
    | mul x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      rw [div_mul_div_comm]; push_cast; rfl
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact (localizationAt A p).mul_mem (le_localizationAt A p a.2) (inv_mem_localizationAt b hb)

theorem isUnitIn_localizationAt_iff {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) (f : A) :
    IsUnitIn (localizationAt A p) f ↔ f ∉ p := by
  constructor
  · rintro ⟨-, hf0, hfi⟩ hfp
    obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff hp).1 hfi
    have hb0 := coe_ne_zero_of_notMem hb
    have : ((f * a : A) : K) = b := by
      push_cast
      have h2 : (f : K) * (f : K)⁻¹ = 1 := mul_inv_cancel₀ hf0
      rw [hab] at h2
      field_simp at h2
      linear_combination h2
    have : f * a = b := Subtype.ext this
    exact hb (this ▸ p.mul_mem_right a hfp)
  · intro hf
    exact ⟨le_localizationAt A p f.2, coe_ne_zero_of_notMem hf, inv_mem_localizationAt f hf⟩

theorem map_div_of_inv_mem {ξ : Subalgebra vk.integer K} {ν : K → ℝ} (h : IsBoundedMulSeminorm ξ ν) {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ)
    (hbi : b⁻¹ ∈ ξ) (hb0 : b ≠ 0) : ν b ≠ 0 ∧ ν (a / b) = ν a / ν b := by
  have h1 : ν b * ν b⁻¹ = 1 := by rw [← h.mul _ hb _ hbi, mul_inv_cancel₀ hb0, h.one]
  have hnb : ν b ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
  refine ⟨hnb, ?_⟩
  have hx : a / b ∈ ξ := by rw [div_eq_mul_inv]; exact ξ.mul_mem ha hbi
  have h2 : ν (a / b) * ν b = ν a := by rw [← h.mul _ hx _ hb, div_mul_cancel₀ _ hb0]
  field_simp; linarith

theorem forall_eq_of_mem_spec_of_eq : ∀ {K : Type u} [Field K] [Algebra k K] {R ξ : Subalgebra vk.integer K} {ν ν' : K → ℝ}, ξ ∈ spec R →
    IsBoundedMulSeminorm ξ ν → IsBoundedMulSeminorm ξ ν' → (∀ f ∈ R, ν f = ν' f) → ∀ f ∈ ξ, ν f = ν' f := by
  intro K _ _ R ξ ν ν' hξ h h' he f hf
  obtain ⟨p, hp, rfl⟩ := hξ
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hf
  have ha := le_localizationAt R p a.2
  have hb' := le_localizationAt R p b.2
  have hbi := inv_mem_localizationAt b hb
  rw [(map_div_of_inv_mem h ha hb' hbi (coe_ne_zero_of_notMem hb)).2, (map_div_of_inv_mem h' ha hb' hbi (coe_ne_zero_of_notMem hb)).2, he _ a.2, he _ b.2]

theorem isUnitIn_iff_of_hasCenter {η : SeminormPoint vk K} {ξ : Subalgebra vk.integer K} (hc : η.HasCenter ξ) {f : K} (hf : f ∈ ξ) :
    IsUnitIn ξ f ↔ η.v f = 1 := by
  obtain ⟨h1, h2⟩ := hc.2 f hf
  constructor
  · intro hu; by_contra hne; exact (h2.1 (lt_of_le_of_ne h1 hne)) hu
  · intro he; by_contra hn; have := h2.2 hn; linarith

theorem seminormPoint_eq_of_support_eq_of_toFun_eq {η η' : SeminormPoint vk K} (h1 : η.R = η'.R) (h2 : η.v = η'.v) : η = η' := by
  cases η; cases η'; dsimp only at h1 h2; subst h1; subst h2; rfl

theorem seminormPoint_ext_of_mem_spec : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {η η' : SeminormPoint vk K}, η.R ∈ spec R →
    η'.R ∈ spec R → (∀ f ∈ R, η.v f = η'.v f) → η = η' := by
  intro K _ _ R η η' h h' he
  obtain ⟨p, hp, hpe⟩ := h
  obtain ⟨p', hp', hpe'⟩ := h'
  have key : ∀ (η : SeminormPoint vk K) (p : Ideal R), p.IsPrime → η.R = localizationAt R p → ∀ f : R, f ∈ p ↔ η.v f = 0 := by
    intro η p hp hpe f
    have hf : (f : K) ∈ η.R := hpe ▸ le_localizationAt R p f.2
    rw [η.supp _ hf, hpe, isUnitIn_localizationAt_iff hp, not_not]
  have hpp : p = p' := by
    ext f; rw [key η p hp hpe, key η' p' hp' hpe', he _ f.2]
  subst hpp
  have hR : η.R = η'.R := hpe.trans hpe'.symm
  refine seminormPoint_eq_of_support_eq_of_toFun_eq hR (funext fun x => ?_)
  by_cases hx : x ∈ η.R
  · obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 (hpe ▸ hx)
    have val : ∀ (η : SeminormPoint vk K), η.R = localizationAt R p → η.v ((a : K) / b) = η.v a / η.v b := by
      intro η hpe
      have ha : (a : K) ∈ η.R := hpe ▸ le_localizationAt R p a.2
      have hb' : (b : K) ∈ η.R := hpe ▸ le_localizationAt R p b.2
      have hbi : (b : K)⁻¹ ∈ η.R := hpe ▸ inv_mem_localizationAt b hb
      have hb0 := coe_ne_zero_of_notMem hb
      have hx' : (a : K) / b ∈ η.R := by rw [div_eq_mul_inv]; exact η.R.mul_mem ha hbi
      have e1 : η.v ((a : K) / b) * η.v b = η.v a := by rw [← η.mul _ hx' _ hb', div_mul_cancel₀ _ hb0]
      have e2 : η.v b ≠ 0 := by
        rw [Ne, η.supp _ hb', not_not]; exact ⟨hb', hb0, hbi⟩
      field_simp; linarith
    rw [val η hpe, val η' hpe', he _ a.2, he _ b.2]
  · rw [η.junk x hx, η'.junk x (hR ▸ hx)]
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints
