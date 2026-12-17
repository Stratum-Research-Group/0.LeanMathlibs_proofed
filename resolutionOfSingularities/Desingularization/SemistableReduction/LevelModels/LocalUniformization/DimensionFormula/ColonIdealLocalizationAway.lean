import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AwaySubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoherenceUnderLocalization
universe u

section
variable {A B : Type*} [CommRing A] [CommRing B]

theorem exists_pow_mul_eq_of_mem_map (φ : A →+* B) (a : A) (hs : ∀ b : B, ∃ n : ℕ, ∃ c : A, φ c = φ a ^ n * b) (I₀ : Ideal A) {b : B}
    (hb : b ∈ I₀.map φ) : ∃ n : ℕ, ∃ c ∈ I₀, φ c = φ a ^ n * b := by
  replace hb : b ∈ Submodule.span B (φ '' (I₀ : Set A)) := hb
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact ⟨0, c, hc, by rw [pow_zero, one_mul]⟩
  | zero => exact ⟨0, 0, I₀.zero_mem, by rw [map_zero, mul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, c, hc, ec⟩ := hx
    obtain ⟨m, d, hd, ed⟩ := hy
    refine ⟨n + m, a ^ m * c + a ^ n * d, I₀.add_mem (I₀.mul_mem_left _ hc) (I₀.mul_mem_left _ hd), ?_⟩
    simp only [map_add, map_mul, map_pow]
    rw [ec, ed]; ring
  | smul r x _ hx =>
    obtain ⟨n, c, hc, ec⟩ := hx
    obtain ⟨m, d, ed⟩ := hs r
    refine ⟨m + n, d * c, I₀.mul_mem_left _ hc, ?_⟩
    rw [map_mul, ec, ed, smul_eq_mul]; ring

theorem mem_map_of_eq_pow_mul (φ : A →+* B) (a : A) (hu : IsUnit (φ a)) {I₀ : Ideal A} {b : B} {n : ℕ} {c : A} (hc : c ∈ I₀)
    (e : φ c = φ a ^ n * b) : b ∈ I₀.map φ := by
  have hb : b = ↑((hu.pow n).unit⁻¹) * φ c := by rw [e, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  rw [hb]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ hc)

theorem exists_fg_map_eq_of_fg (φ : A →+* B) (a : A) (hu : IsUnit (φ a)) (hs : ∀ b : B, ∃ n : ℕ, ∃ c : A, φ c = φ a ^ n * b)
    {I : Ideal B} (hI : I.FG) : ∃ I₀ : Ideal A, I₀.FG ∧ I₀.map φ = I := by
  classical
  obtain ⟨s, rfl⟩ := hI
  choose n c hc using hs
  refine ⟨Ideal.span ((s.image c : Finset A) : Set A), ⟨s.image c, rfl⟩, le_antisymm ?_ ?_⟩
  · rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    rw [hc g]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.2 hg))
  · rw [Ideal.span_le]
    intro g hg
    exact mem_map_of_eq_pow_mul φ a hu (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem c hg))) (hc g)

theorem inf_map_eq_map_inf (φ : A →+* B) (hinj : Function.Injective φ) (a : A) (hu : IsUnit (φ a))
    (hs : ∀ b : B, ∃ n : ℕ, ∃ c : A, φ c = φ a ^ n * b) (I₀ J₀ : Ideal A) :
    I₀.map φ ⊓ J₀.map φ = (I₀ ⊓ J₀).map φ := by
  refine le_antisymm (fun b hb => ?_) (Ideal.map_inf_le φ)
  obtain ⟨hbI, hbJ⟩ := Submodule.mem_inf.1 hb
  obtain ⟨n, c, hc, ec⟩ := exists_pow_mul_eq_of_mem_map φ a hs I₀ hbI
  obtain ⟨m, d, hd, ed⟩ := exists_pow_mul_eq_of_mem_map φ a hs J₀ hbJ
  have e : a ^ m * c = a ^ n * d := hinj (by simp only [map_mul, map_pow]; rw [ec, ed]; ring)
  refine mem_map_of_eq_pow_mul φ a hu (n := m + n) (c := a ^ m * c)
    (Submodule.mem_inf.2 ⟨I₀.mul_mem_left _ hc, by rw [e]; exact J₀.mul_mem_left _ hd⟩) ?_
  simp only [map_mul, map_pow]; rw [ec]; ring

theorem mem_colon_span_of_forall_mul_mem {I₀ : Ideal A} {t : Set A} {y : A} (h : ∀ g ∈ t, y * g ∈ I₀) :
    y ∈ I₀.colon (Ideal.span t) := by
  rw [Submodule.mem_colon]
  intro p hp
  replace hp : p ∈ Submodule.span A t := hp
  induction hp using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [smul_zero]; exact I₀.zero_mem
  | add x z _ _ hx hz => rw [smul_add]; exact I₀.add_mem hx hz
  | smul r x _ hx => rw [smul_comm]; exact I₀.smul_mem r hx

theorem colon_map_eq_map_colon (φ : A →+* B) (hinj : Function.Injective φ) (a : A) (hu : IsUnit (φ a))
    (hs : ∀ b : B, ∃ n : ℕ, ∃ c : A, φ c = φ a ^ n * b) (I₀ : Ideal A) (t : Finset A) :
    (I₀.map φ).colon ((Ideal.span (t : Set A)).map φ) = (I₀.colon (Ideal.span (t : Set A))).map φ := by
  classical
  apply le_antisymm
  · intro b hb
    rw [Submodule.mem_colon] at hb
    have hg : ∀ g ∈ t, ∃ m : ℕ, ∃ e ∈ I₀, φ e = φ a ^ m * (b * φ g) := fun g hg' =>
      exists_pow_mul_eq_of_mem_map φ a hs I₀ (hb (φ g) (Ideal.mem_map_of_mem φ (Ideal.subset_span (Finset.mem_coe.2 hg'))))
    choose! m e he hme using hg
    obtain ⟨n, c, ec⟩ := hs b
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ g ∈ t, m g ≤ M := ⟨t.sup m, fun g hg' => Finset.le_sup hg'⟩
    have hy : a ^ M * c ∈ I₀.colon (Ideal.span (t : Set A)) := by
      refine mem_colon_span_of_forall_mul_mem fun g hg' => ?_
      obtain ⟨k, hk⟩ : ∃ k, M = m g + k := ⟨M - m g, by have := hM g hg'; omega⟩
      have e1 : a ^ M * c * g = a ^ (n + k) * e g := hinj (by
        rw [hk]; simp only [map_mul, map_pow, pow_add]; rw [ec, hme g hg']; ring)
      rw [e1]; exact I₀.mul_mem_left _ (he g hg')
    exact mem_map_of_eq_pow_mul φ a hu (n := M + n) hy (by simp only [map_mul, map_pow]; rw [ec]; ring)
  · rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, Submodule.mem_colon]
    rw [Submodule.mem_colon] at hy
    intro p hp
    replace hp : p ∈ Submodule.span B (φ '' ((Ideal.span (t : Set A) : Ideal A) : Set A)) := hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      rw [smul_eq_mul, ← map_mul]
      exact Ideal.mem_map_of_mem φ (hy j hj)
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [smul_add]; exact Submodule.add_mem _ hx hz
    | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx

theorem fg_inf_and_fg_colon_of_injective_away (φ : A →+* B) (hinj : Function.Injective φ) (a : A) (hu : IsUnit (φ a))
    (hs : ∀ b : B, ∃ n : ℕ, ∃ c : A, φ c = φ a ^ n * b)
    (hA : ∀ I J : Ideal A, I.FG → J.FG → (I ⊓ J).FG ∧ (I.colon J).FG) :
    ∀ I J : Ideal B, I.FG → J.FG → (I ⊓ J).FG ∧ (I.colon J).FG := by
  intro I J hI hJ
  obtain ⟨I₀, hI₀, rfl⟩ := exists_fg_map_eq_of_fg φ a hu hs hI
  obtain ⟨J₀, hJ₀, rfl⟩ := exists_fg_map_eq_of_fg φ a hu hs hJ
  obtain ⟨t, rfl⟩ := hJ₀
  have h := hA I₀ (Ideal.span (t : Set A)) hI₀ ⟨t, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [inf_map_eq_map_inf φ hinj a hu hs]; exact h.1.map φ
  · rw [colon_map_eq_map_colon φ hinj a hu hs]; exact h.2.map φ

end

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem fg_inf_and_fg_colon_away {R : Subalgebra vk.integer K} {f : K} (hf : f ∈ R) (hf0 : f ≠ 0)
    (hR : ∀ I J : Ideal R, I.FG → J.FG → (I ⊓ J).FG ∧ (I.colon J).FG) :
    ∀ I J : Ideal (away R f), I.FG → J.FG → (I ⊓ J).FG ∧ (I.colon J).FG := by
  refine fg_inf_and_fg_colon_of_injective_away (Subalgebra.inclusion (UniformizerPowers.le_away R f)).toRingHom (Subalgebra.inclusion_injective _)
    ⟨f, hf⟩ ?_ ?_ hR
  · refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, UniformizerPowers.inv_mem_away R f⟩, ?_⟩
    apply Subtype.ext
    simp [hf0]
  · intro b
    obtain ⟨n, hn⟩ := (UniformizerPowers.mem_away hf hf0).1 b.2
    refine ⟨n, ⟨_, hn⟩, ?_⟩
    apply Subtype.ext
    simp

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoherenceUnderLocalization
