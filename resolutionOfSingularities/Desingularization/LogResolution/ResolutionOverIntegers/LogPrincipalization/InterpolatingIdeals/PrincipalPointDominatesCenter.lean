import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CenteredValuationIntegers
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra
universe u

namespace CenterIntegerSubalgebra
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

private theorem coe_ne_zero_of_notMem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

private theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

private theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_notMem hs) (coe_ne_zero_of_notMem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

private theorem isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_notMem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

private theorem mem_localizationAt_of_isIntegral {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (hA : ∀ x : K, IsIntegral A x → x ∈ A)
    (x : K) (hx : IsIntegral (localizationAt A p) x) : x ∈ localizationAt A p := by
  letI : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  haveI : IsScalarTower A (localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization p.primeCompl (localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_notMem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  refine (mem_localizationAt_iff hp).2 ⟨⟨_, hA _ hm⟩, m, m.2, ?_⟩
  show x = ((m : A) : K) * x / _
  rw [mul_div_cancel_left₀ _ (coe_ne_zero_of_notMem m.2)]

private theorem mem_normalization_of_isIntegral (B : Subalgebra k K) (x : K) (hx : IsIntegral (normalization B) x) : x ∈ normalization B :=
  Algebra.subset_adjoin (RadiusTorsor.isIntegral_of_isIntegral_normalization hx)

private theorem normalization_le_of_le {C R : Subalgebra k K} (hCR : C ≤ R) (hR : ∀ x : K, IsIntegral R x → x ∈ R) :
    normalization C ≤ R := by
  apply Algebra.adjoin_le
  rintro x ⟨p, hm, hp⟩
  apply hR
  refine ⟨p.map (Subalgebra.inclusion hCR).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]; exact hp
end CenterIntegerSubalgebra

theorem principalPointDominatesCenter {k : Type u} [CommRing k] : PrincipalPointDominatesCenter k := by
  intro K' _ _ j F J J' w _ _ _ R hR R₁ hR₁ hP c c₁
  obtain ⟨R₀, hR₀, jj, hjj, hj0, A, hA, ⟨p, hp, hR₁e⟩, hd₁⟩ := hR₁
  obtain ⟨R₀', hR₀', jj', _, _, A', hA', ⟨p', hp', hRe⟩, hd⟩ := hR
  have c0 := isCentredAt_of_dominates c₁ hd₁
  have e : R₀' = R₀ := eq_of_isCentredAt_of_isNormalVariety F.var hR₀' hR₀ (isCentredAt_of_dominates c hd) c0
  rw [e] at hd
  have hO : ∀ x ∈ R, x ∈ integerSubalgebra w := fun x hx => ⟨c.1 hx, (c.2 x hx).1⟩
  have hO₁ : ∀ x ∈ R₁, x ∈ integerSubalgebra w := fun x hx => ⟨c₁.1 hx, (c₁.2 x hx).1⟩
  have hAR₁ : A ≤ R₁ := by rw [hR₁e]; exact le_localizationAt A p
  have hq : ∀ f ∈ J R₀, f / jj ∈ integerSubalgebra w := by
    intro f hf
    refine hO₁ _ (hAR₁ ?_)
    rw [hA]
    have hm : f / jj ∈ Algebra.adjoin k ((R₀ : Set K') ∪ (fun f => f / jj) '' J R₀) :=
      Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
    exact Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨f / jj, hm⟩ :
      Algebra.adjoin k ((R₀ : Set K') ∪ (fun f => f / jj) '' J R₀))))
  have hgen : ∀ x ∈ Submodule.span R {f | ∃ R'' ∈ F.X, Dominates R R'' ∧ f ∈ J R''},
      x / jj ∈ integerSubalgebra w := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨R'', hR'', hd'', hx''⟩ := hx
      have e'' : R'' = R₀ := eq_of_isCentredAt_of_isNormalVariety F.var hR'' hR₀ (isCentredAt_of_dominates c hd'') c0
      rw [e''] at hx''
      exact hq x hx''
    | zero => rw [zero_div]; exact (integerSubalgebra w).zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      exact mul_mem (hO _ a.2) hx
  obtain ⟨g, hg⟩ := hP
  have hg' : Submodule.span R {f | ∃ R'' ∈ F.X, Dominates R R'' ∧ f ∈ J R''} =
      Submodule.span R {g} :=
    SetLike.coe_injective hg
  have hgmem : g ∈ Submodule.span R {f | ∃ R'' ∈ F.X, Dominates R R'' ∧ f ∈ J R''} := by
    rw [hg']; exact Submodule.subset_span rfl
  have hjmem : jj ∈ Submodule.span R {f | ∃ R'' ∈ F.X, Dominates R R'' ∧ f ∈ J R''} :=
    Submodule.subset_span ⟨R₀, hR₀, hd, hjj⟩
  rw [hg'] at hjmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hjmem
  rw [Subalgebra.smul_def, smul_eq_mul] at hr
  have hgj := hgen g hgmem
  have h1 : (r : K') * (g / jj) = 1 := by rw [← mul_div_assoc, hr, div_self hj0]
  have hrO := hO _ r.2
  have hv : w.v (r : K') * w.v (g / jj) = 1 := by rw [← w.mul _ hrO.1 _ hgj.1, h1, w.one]
  have hvr : w.v (r : K') = 1 :=
    le_antisymm hrO.2 (by nlinarith [hrO.2, hgj.2, w.nonneg (r : K'), w.nonneg (g / jj)])
  have hu := isUnitIn_of_isCentredAt_of_toFun_eq_one c r.2 hvr
  have hJR : ∀ f ∈ J R₀, f / jj ∈ R := by
    intro f hf
    have hfm : f ∈ Submodule.span R {f | ∃ R'' ∈ F.X, Dominates R R'' ∧ f ∈ J R''} :=
      Submodule.subset_span ⟨R₀, hR₀, hd, hf⟩
    rw [hg'] at hfm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hfm
    rw [Subalgebra.smul_def, smul_eq_mul] at ha
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hj0 hr.symm
    have : f / jj = (a : K') * (r : K')⁻¹ := by
      rw [← ha, ← hr]; field_simp [hu.2.1, hg0]
    rw [this]
    exact mul_mem a.2 hu.2.2
  have hBR : Algebra.adjoin k ((R₀ : Set K') ∪ (fun f => f / jj) '' J R₀) ≤ R := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hd.1 hx
    · exact hJR f hf
  have hnorm : ∀ x : K', IsIntegral R x → x ∈ R := by
    rw [hRe]; exact mem_localizationAt_of_isIntegral hp' (by rw [hA']; exact mem_normalization_of_isIntegral _)
  have hAR : A ≤ R := by rw [hA]; exact normalization_le_of_le hBR hnorm
  have hle : R₁ ≤ R := by
    rw [hR₁e]
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAR hx
    · have hub := isUnitIn_localizationAt hb
      rw [← hR₁e] at hub
      exact (isUnitIn_of_isCentredAt_of_toFun_eq_one c (hAR b.2) (toFun_eq_one_of_isUnitIn c₁ hub)).2.2
  exact ⟨hle, fun f hf => ⟨hle hf.1, fun hu' => hf.2 (isUnitIn_of_isCentredAt_of_toFun_eq_one c₁ hf.1 (toFun_eq_one_of_isUnitIn c hu'))⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen
