import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificGoodChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_span_singleton {R : Subalgebra vk.integer K} {x y : K} :
    x ∈ span R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_radical_singleton {R : Subalgebra vk.integer K} {x y : K} :
    x ∈ GlobalPrincipalization.radical R {y} ↔ x ∈ R ∧ ∃ n : ℕ, ∃ r ∈ R, x ^ n = r * y := by
  unfold GlobalPrincipalization.radical
  simp only [Set.mem_ofPred_eq, mem_span_singleton]

theorem mem_radical_singleton_trans {R : Subalgebra vk.integer K} {x y z : K} (h1 : x ∈ GlobalPrincipalization.radical R {y}) (h2 : y ∈ GlobalPrincipalization.radical R {z}) :
    x ∈ GlobalPrincipalization.radical R {z} := by
  rw [mem_radical_singleton] at *
  obtain ⟨hx, n, r, hr, e⟩ := h1
  obtain ⟨_, m, s, hs, e'⟩ := h2
  refine ⟨hx, n * m, r ^ m * s, R.mul_mem (R.pow_mem hr m) hs, ?_⟩
  rw [pow_mul, e, mul_pow, e']
  ring

theorem radical_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {x y : K} (h1 : x ∈ GlobalPrincipalization.radical R {y}) :
    x ∈ GlobalPrincipalization.radical R' {y} := by
  rw [mem_radical_singleton] at *
  obtain ⟨hx, n, r, hr, e⟩ := h1
  exact ⟨h hx, n, r, h hr, e⟩

theorem mem_radical_singleton_self {R : Subalgebra vk.integer K} {x : K} (hx : x ∈ R) : x ∈ GlobalPrincipalization.radical R {x} :=
  mem_radical_singleton.2 ⟨hx, 1, 1, R.one_mem, by ring⟩

theorem radical_singleton_eq_of_mem {R : Subalgebra vk.integer K} {y z : K} (h1 : y ∈ GlobalPrincipalization.radical R {z}) (h2 : z ∈ GlobalPrincipalization.radical R {y}) :
    GlobalPrincipalization.radical R {y} = GlobalPrincipalization.radical R {z} := by
  ext x
  exact ⟨fun h => mem_radical_singleton_trans h h1, fun h => mem_radical_singleton_trans h h2⟩

theorem span_span_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') (S : Set K) :
    span R' (span R S) = span R' S := by
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ => Submodule.add_mem _) (fun r y _ hy => ?_) hx
    have : r • y = (⟨r, h r.2⟩ : R') • y := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono Submodule.subset_span

theorem radical_span (R : Subalgebra vk.integer K) (S : Set K) : GlobalPrincipalization.radical R (span R S) = GlobalPrincipalization.radical R S := by
  unfold GlobalPrincipalization.radical
  rw [span_span_of_le le_rfl]

theorem div_mem_of_mem_span {R R₃ : Subalgebra vk.integer K} (h : R ≤ R₃) {c : K} {S : Set K} (hS : ∀ s ∈ S, s / c ∈ R₃) :
    ∀ f ∈ span R S, f / c ∈ R₃ := by
  intro f hf
  refine Submodule.span_induction (p := fun f _ => f / c ∈ R₃) (fun y hy => hS y hy) (by simp)
    (fun x y _ _ hx hy => by rw [add_div]; exact R₃.add_mem hx hy) (fun r x _ hx => ?_) hf
  rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
  exact R₃.mul_mem (h r.2) hx

theorem le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem isIntegral_of_algebraMap_comp {B C : Type*} [CommRing B] [CommRing C] [Algebra B K] [Algebra C K] (f : B →+* C)
    (hf : ∀ b, algebraMap C K (f b) = algebraMap B K b) {x : K} (hx : IsIntegral B x) : IsIntegral C x := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨p.map f, hp.map f, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap C K).comp f = algebraMap B K := RingHom.ext hf
  rw [this]
  exact he

theorem isIntegral_mono {A B : Subalgebra vk.integer K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x :=
  isIntegral_of_algebraMap_comp (Subalgebra.inclusion h).toRingHom (fun _ => rfl) hx

theorem isIntegral_of_mem {A : Subalgebra vk.integer K} {x : K} (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (R := A) (A := K) (x := ⟨x, hx⟩)

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ normalization A := fun _ hx =>
  Algebra.subset_adjoin (isIntegral_of_mem hx)

theorem isIntegral_of_mem_normalization {A : Subalgebra vk.integer K} {x : K} (hx : x ∈ normalization A) : IsIntegral A x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hy
  | algebraMap r => exact isIntegral_of_mem (A.algebraMap_mem r)
  | add y z _ _ hy hz => exact hy.add hz
  | mul y z _ _ hy hz => exact hy.mul hz

theorem mem_normalization_of_isIntegral (A : Subalgebra vk.integer K) {x : K} (hx : IsIntegral (normalization A) x) : x ∈ normalization A := by
  have h1 : ∀ y ∈ normalization A, y ∈ integralClosure A K := fun y hy => isIntegral_of_mem_normalization hy
  let f : normalization A →+* integralClosure A K :=
    { toFun := fun b => ⟨b.1, h1 b.1 b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hx' : IsIntegral (integralClosure A K) x := isIntegral_of_algebraMap_comp f (fun _ => rfl) hx
  have h : x ∈ (⊥ : Subalgebra (integralClosure A K) K) := by
    rw [← integralClosure_idem (R := A) (A := K)]
    exact hx'
  obtain ⟨y, rfl⟩ := Algebra.mem_bot.mp h
  exact Algebra.subset_adjoin y.2

theorem normalization_le {X R : Subalgebra vk.integer K} (h : X ≤ R) (hR : ∀ x, IsIntegral R x → x ∈ R) : normalization X ≤ R :=
  Algebra.adjoin_le fun x hx => hR x (isIntegral_mono h hx)

theorem mem_of_pow_mem_of_mem_spec (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (hA : ∀ x, IsIntegral A x → x ∈ A) (hR : R ∈ spec A)
    {y : K} {n : ℕ} (hn : 0 < n) (hy : y ^ n ∈ R) : y ∈ R := by
  obtain ⟨_, hl⟩ := (hB.spec_iff).1 hR
  obtain ⟨a, ha, b, hb, hu, e⟩ := hl.2 _ hy
  have hb0 : b ≠ 0 := hu.2.1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e2 : (b * y) ^ (m + 1) = a * b ^ m := by
    rw [mul_pow, e, pow_succ]
    field_simp
  have hby : b * y ∈ A :=
    hA _ (IsIntegral.of_pow hn (by rw [e2]; exact isIntegral_of_mem (A.mul_mem ha (A.pow_mem hb m))))
  have : y = (b * y) * b⁻¹ := by field_simp
  rw [this]
  exact R.mul_mem (hl.1 hby) hu.2.2

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
