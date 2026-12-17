import Mathlib
import Foliation.AllRanks.Global.Stages.NormalizationRootChartBasics

universe u

namespace Foliation.AllRanks.Global.Stages

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

set_option linter.style.haveILetI false

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def IsIntClosedInFracE (T : Subalgebra k E) : Prop := ∀ x : E, x ∈ fracE T → IsIntegral T x → x ∈ T

theorem isIntClosedInFracE_of_normal {T : Subalgebra k E} (h : IsNormalDomE T) : IsIntClosedInFracE T := h.2

theorem isIntegral_trans_subalgebra {A B : Subalgebra k E} (hAB : A ≤ B) (hint : ∀ y ∈ B, IsIntegral A y) {x : E}
    (hx : IsIntegral B x) : IsIntegral A x := by
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral A B := ⟨fun y => by
    have hinj : Function.Injective (IsScalarTower.toAlgHom A B E) := Subtype.val_injective
    exact (isIntegral_algHom_iff _ hinj).1 (hint y y.2)⟩
  exact isIntegral_trans x hx

theorem isIntClosedInFracE_integralClosure_inf (A : Subalgebra k E) (L : IntermediateField k E) :
    IsIntClosedInFracE ((integralClosure A E).restrictScalars k ⊓ L.toSubalgebra) := by
  intro x hx hi
  have hxS : IsIntegral ((integralClosure A E).restrictScalars k) x := isIntegral_mono_subalgebra inf_le_left hi
  have hAS : A ≤ (integralClosure A E).restrictScalars k := fun y hy => isIntegral_subalgebra_of_mem hy
  have hxA : IsIntegral A x := isIntegral_trans_subalgebra hAS (fun y hy => hy) hxS
  refine ⟨hxA, ?_⟩
  obtain ⟨a, ha, b, hb, _, rfl⟩ := hx
  exact L.div_mem ha.2 hb.2

theorem isIntClosedInFracE_normE (C : Subalgebra k E) : IsIntClosedInFracE (normE C) := isIntClosedInFracE_integralClosure_inf C _

theorem isIntClosedInFracE_rootChart (B : Subalgebra k E) (J : Set E) (ph s : E) : IsIntClosedInFracE (rootChart B J ph s) := isIntClosedInFracE_integralClosure_inf _ _

theorem mem_of_isIntegral_of_mem_adjoin_of_closed {C B : Subalgebra k E} (hCB : C ≤ B) (hB : IsIntClosedInFracE B) {x : E}
    (hxi : IsIntegral B x) (hxa : x ∈ IntermediateField.adjoin k (C : Set E)) : x ∈ B := by
  rw [IntermediateField.mem_adjoin_iff_div] at hxa
  obtain ⟨r, hr, s, hs, rfl⟩ := hxa
  rw [Algebra.adjoin_eq] at hr hs
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact B.zero_mem
  · exact hB _ ⟨r, hCB hr, s, hCB hs, h0, rfl⟩ hxi

theorem normE_le_of_closed {C B : Subalgebra k E} (hCB : C ≤ B) (hB : IsIntClosedInFracE B) : normE C ≤ B := fun x hx =>
  mem_of_isIntegral_of_mem_adjoin_of_closed hCB hB (isIntegral_mono_subalgebra hCB hx.1) hx.2

theorem rootChart_le_of_closed {B T : Subalgebra k E} (J : Set E) (ph s : E) (hT : IsIntClosedInFracE T) (hBT : B ≤ T)
    (hJT : ∀ x ∈ J, x / ph ∈ T) (hsT : s ∈ T) : rootChart B J ph s ≤ T := by
  intro x ⟨hi, ha⟩
  have h1 : Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J) ≤ T := Algebra.adjoin_le (by
    rintro y (hy | ⟨z, hz, rfl⟩)
    · exact hBT hy
    · exact hJT z hz)
  have h2 : Algebra.adjoin k ((B : Set E) ∪ {s}) ≤ T := Algebra.adjoin_le (by
    rintro y (hy | rfl)
    · exact hBT hy
    · exact hsT)
  refine mem_of_isIntegral_of_mem_adjoin_of_closed h2 hT (isIntegral_mono_subalgebra h1 hi) ?_
  exact IntermediateField.adjoin.mono k _ _ (Algebra.subset_adjoin) ha

theorem autImage_rootChart_le_of_closed (K : IntermediateField k E) (σ : E ≃ₐ[K] E) {B' T : Subalgebra k E} (J' : Set E)
    (ph' s' : E) (hT : IsIntClosedInFracE T) (hBT : autImage K σ B' ≤ T) (hJT : ∀ x ∈ J', σ x / σ ph' ∈ T) (hsT : σ s' ∈ T) :
    autImage K σ (rootChart B' J' ph' s') ≤ T := by
  rintro _ ⟨x, ⟨hi, ha⟩, rfl⟩
  let τ : E →ₐ[k] E := σ.toAlgHom.restrictScalars k
  have h1 : (Algebra.adjoin k ((B' : Set E) ∪ (fun f => f / ph') '' J')).map τ ≤ T := by
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨y, (hy | ⟨z, hz, rfl⟩), rfl⟩
    · exact hBT ⟨y, hy, rfl⟩
    · show τ (z / ph') ∈ T
      rw [map_div₀]; exact hJT z hz
  have hi' : IsIntegral T (τ x) := by
    set A := Algebra.adjoin k ((B' : Set E) ∪ (fun f => f / ph') '' J') with hA
    have h3 : IsIntegral (A.map τ) (τ x) :=
      IsIntegral.map_of_comp_eq (τ.subalgebraMap A).toRingHom τ.toRingHom (RingHom.ext fun _ => rfl) hi
    exact isIntegral_mono_subalgebra h1 h3
  have h2 : Algebra.adjoin k ((autImage K σ B' : Set E) ∪ {σ s'}) ≤ T := Algebra.adjoin_le (by
    rintro y (hy | rfl)
    · exact hBT hy
    · exact hsT)
  refine mem_of_isIntegral_of_mem_adjoin_of_closed h2 hT hi' ?_
  have h4 : τ x ∈ (IntermediateField.adjoin k ((B' : Set E) ∪ {s'})).map τ := ⟨x, ha, rfl⟩
  rw [IntermediateField.adjoin_map] at h4
  refine IntermediateField.adjoin.mono k _ _ ?_ h4
  rintro _ ⟨y, (hy | rfl), rfl⟩
  · exact Algebra.subset_adjoin (Or.inl ⟨y, hy, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inr rfl)

theorem spanIn_subset_of_subset {C : Subalgebra k E} {S : Set E} (hS : S ⊆ C) : spanIn C S ⊆ C := by
  intro x hx
  have hx' : x ∈ Submodule.span C S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact C.zero_mem
  | add a b _ _ ha hb => exact C.add_mem ha hb
  | smul c a _ ha =>
    show (c : E) * a ∈ C
    exact C.mul_mem c.2 ha

theorem subset_spanIn_self (C : Subalgebra k E) (S : Set E) : S ⊆ spanIn C S := fun _ hx => Submodule.subset_span hx

theorem idealSet_comap_inclusion_eq_inter {R D : Subalgebra k E} (h : R ≤ D) (P : Ideal D) :
    idealSet (P.comap (Subalgebra.inclusion h)) = idealSet P ∩ (R : Set E) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨Subalgebra.inclusion h y, hy, rfl⟩, y.2⟩
  · rintro ⟨⟨y, hy, rfl⟩, hxR⟩
    refine ⟨⟨y, hxR⟩, ?_, rfl⟩
    show Subalgebra.inclusion h ⟨y, hxR⟩ ∈ P
    have : Subalgebra.inclusion h ⟨(y : E), hxR⟩ = y := Subtype.ext rfl
    rw [this]; exact hy

theorem zero_mem_idealSet {D : Subalgebra k E} (P : Ideal D) : (0 : E) ∈ idealSet P := ⟨0, P.zero_mem, rfl⟩

theorem isEtaleOver_trans {A B C : Subalgebra k E} (h1 : IsEtaleOver A B) (h2 : IsEtaleOver B C) : IsEtaleOver A C := by
  obtain ⟨hAB, e1⟩ := h1
  obtain ⟨hBC, e2⟩ := h2
  refine ⟨hAB.trans hBC, ?_⟩
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  letI : Algebra B C := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  letI : Algebra A C := (Subalgebra.inclusion (hAB.trans hBC)).toRingHom.toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := e1
  haveI := e2
  exact Algebra.Etale.comp A B C

theorem subalgebra_le_awayE (A : Subalgebra k E) (f : E) : A ≤ awayE A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_awayE_self (A : Subalgebra k E) (f : E) : f⁻¹ ∈ awayE A f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem exists_eq_div_pow_of_mem_awayE (A : Subalgebra k E) (f : E) (hfA : f ∈ A) {z : E}
    (hz : z ∈ awayE A f) : ∃ a ∈ A, ∃ n : ℕ, z = a / f ^ n := by
  let T : Subalgebra k E :=
    { carrier := {z | ∃ a ∈ A, ∃ n : ℕ, z = a / f ^ n}
      mul_mem' := by
        rintro _ _ ⟨a, ha, n, rfl⟩ ⟨b, hb, l, rfl⟩
        exact ⟨a * b, mul_mem ha hb, n + l, by rw [pow_add, div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, n, rfl⟩ ⟨b, hb, l, rfl⟩
        by_cases hf0 : f = 0
        · subst hf0
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · rcases Nat.eq_zero_or_pos l with rfl | hl
            · exact ⟨a + b, add_mem ha hb, 0, by simp⟩
            · exact ⟨a, ha, 0, by simp [zero_pow hl.ne']⟩
          · rcases Nat.eq_zero_or_pos l with rfl | hl
            · exact ⟨b, hb, 0, by simp [zero_pow hn.ne']⟩
            · exact ⟨0, A.zero_mem, 0, by simp [zero_pow hn.ne', zero_pow hl.ne']⟩
        refine ⟨a * f ^ l + b * f ^ n, add_mem (mul_mem ha (pow_mem hfA l)) (mul_mem hb (pow_mem hfA n)),
          n + l, ?_⟩
        rw [pow_add]; field_simp
      algebraMap_mem' := fun c => ⟨algebraMap k E c, A.algebraMap_mem c, 0, by simp⟩ }
  have hle : awayE A f ≤ T := by
    unfold awayE
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | hy)
    · exact ⟨y, hy, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨1, A.one_mem, 1, by rw [hy, pow_one, one_div]⟩
  exact hle hz

theorem awayE_isLocalization_away (A : Subalgebra k E) (f : E) (hfA : f ∈ A) (hf0 : f ≠ 0) :
    letI := (Subalgebra.inclusion (subalgebra_le_awayE A f)).toRingHom.toAlgebra
    IsLocalization.Away (⟨f, hfA⟩ : A) (awayE A f) := by
  letI := (Subalgebra.inclusion (subalgebra_le_awayE A f)).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨(f⁻¹) ^ n, pow_mem (inv_mem_awayE_self A f) n⟩, Subtype.ext ?_⟩
    show (f ^ n) * (f⁻¹) ^ n = 1
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hf0)]
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha, n, rfl⟩ := exists_eq_div_pow_of_mem_awayE A f hfA hz
    refine ⟨(⟨a, ha⟩, ⟨⟨f, hfA⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show a / f ^ n * f ^ n = a
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hf0)]
  · intro x y hxy
    exact ⟨1, by rw [Subalgebra.inclusion_injective _ hxy]⟩

theorem isEtaleOver_awayE (A : Subalgebra k E) (f : E) (hfA : f ∈ A) (hf0 : f ≠ 0) : IsEtaleOver A (awayE A f) := by
  refine ⟨subalgebra_le_awayE A f, ?_⟩
  letI := (Subalgebra.inclusion (subalgebra_le_awayE A f)).toRingHom.toAlgebra
  haveI := awayE_isLocalization_away A f hfA hf0
  exact Algebra.Etale.of_isLocalizationAway (⟨f, hfA⟩ : A)

theorem fg_of_isEtaleOver {A C : Subalgebra k E} (hA : A.FG) (h : IsEtaleOver A C) : C.FG := by
  obtain ⟨hAC, he⟩ := h
  letI : Algebra A C := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
  haveI : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := he
  rw [Subalgebra.fg_iff_finiteType] at hA ⊢
  have h2 : Algebra.FiniteType A C := inferInstance
  exact Algebra.FiniteType.trans (S := A) hA h2

theorem isIntClosedInFracE_awayE {R : Subalgebra k E} (hR : IsIntClosedInFracE R) {g : E} (hg : g ∈ R) (hg0 : g ≠ 0) : IsIntClosedInFracE (awayE R g) := by
  intro x hx hi
  letI : Algebra R (awayE R g) := (Subalgebra.inclusion (subalgebra_le_awayE R g)).toRingHom.toAlgebra
  haveI := awayE_isLocalization_away R g hg hg0
  haveI : IsScalarTower R (awayE R g) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨_, n, rfl⟩, hm⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨g, hg⟩ : R)) x hi
  have hsm : ((⟨(⟨g, hg⟩ : R) ^ n, n, rfl⟩ : Submonoid.powers (⟨g, hg⟩ : R)) • x) = g ^ n * x := by
    rw [Submonoid.smul_def, Algebra.smul_def]; rfl
  rw [hsm] at hm
  have hfr : g ^ n * x ∈ fracE R := by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
    obtain ⟨a', ha', m, rfl⟩ := exists_eq_div_pow_of_mem_awayE R g hg ha
    obtain ⟨b', hb', l, rfl⟩ := exists_eq_div_pow_of_mem_awayE R g hg hb
    have hb'0 : b' ≠ 0 := by rintro rfl; exact hb0 (zero_div _)
    refine ⟨g ^ n * a' * g ^ l, R.mul_mem (R.mul_mem (R.pow_mem hg n) ha') (R.pow_mem hg l),
      b' * g ^ m, R.mul_mem hb' (R.pow_mem hg m), mul_ne_zero hb'0 (pow_ne_zero _ hg0), ?_⟩
    field_simp
  have h1 : g ^ n * x ∈ R := hR _ hfr hm
  have : x = g ^ n * x * (g⁻¹) ^ n := by
    rw [inv_pow, mul_comm (g ^ n) x, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg0), mul_one]
  rw [this]
  exact (awayE R g).mul_mem (subalgebra_le_awayE R g h1) ((awayE R g).pow_mem (inv_mem_awayE_self R g) n)

theorem isNormalDomE_autImage (K : IntermediateField k E) (σ : E ≃ₐ[K] E) {B : Subalgebra k E} (hB : IsNormalDomE B) :
    IsNormalDomE (autImage K σ B) := by
  refine ⟨hB.1.map _, ?_⟩
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hb0, rfl⟩ hi
  let τ : E →ₐ[k] E := σ.symm.toAlgHom.restrictScalars k
  have hτσ : ∀ y : E, τ (σ y) = y := fun y => σ.symm_apply_apply y
  have hle : (autImage K σ B).map τ ≤ B := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    show τ (σ y) ∈ B
    rw [hτσ]; exact hy
  have h3 : IsIntegral ((autImage K σ B).map τ) (τ (σ.toAlgHom.restrictScalars k a / σ.toAlgHom.restrictScalars k b)) :=
    IsIntegral.map_of_comp_eq (τ.subalgebraMap (autImage K σ B)).toRingHom τ.toRingHom (RingHom.ext fun _ => rfl) hi
  have h4 : τ (σ.toAlgHom.restrictScalars k a / σ.toAlgHom.restrictScalars k b) = a / b := by
    rw [map_div₀]; exact congrArg₂ (· / ·) (hτσ a) (hτσ b)
  rw [h4] at h3
  have hb0' : b ≠ 0 := by rintro rfl; exact hb0 (map_zero _)
  have hab : a / b ∈ B := hB.2 _ ⟨a, ha, b, hb, hb0', rfl⟩ (isIntegral_mono_subalgebra hle h3)
  refine ⟨a / b, hab, ?_⟩
  exact map_div₀ _ a b

theorem autImage_rootChart (K : IntermediateField k E) (σ : E ≃ₐ[K] E) (B' : Subalgebra k E) (J' : Set E)
    (ph' s' : E) (e : ℕ) (he : 0 < e) (hs' : s' ^ e = ph') (hJ' : J' ⊆ B') (hph' : ph' ∈ B') :
    autImage K σ (rootChart B' J' ph' s') = rootChart (autImage K σ B') (σ '' J') (σ ph') (σ s') := by
  have hJσ : σ '' J' ⊆ autImage K σ B' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hJ' hx, rfl⟩
  have hphσ : σ ph' ∈ autImage K σ B' := ⟨ph', hph', rfl⟩
  have hsσ : (σ s') ^ e = σ ph' := by rw [← map_pow, hs']
  apply le_antisymm
  · refine autImage_rootChart_le_of_closed K σ J' ph' s' (isIntClosedInFracE_rootChart _ _ _ _) (base_le_rootChart _ _ _ _)
      (fun x hx => div_mem_rootChart _ _ _ _ hJσ hphσ ⟨x, hx, rfl⟩) (root_mem_rootChart _ _ _ _ e he hsσ hphσ)
  · have h := autImage_rootChart_le_of_closed K σ.symm (B' := autImage K σ B') (T := rootChart B' J' ph' s') (σ '' J') (σ ph') (σ s')
      (isIntClosedInFracE_rootChart _ _ _ _)
      (by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        show σ.symm (σ y) ∈ _
        rw [σ.symm_apply_apply]; exact base_le_rootChart _ _ _ _ hy)
      (by
        rintro _ ⟨x, hx, rfl⟩
        rw [σ.symm_apply_apply, σ.symm_apply_apply]
        exact div_mem_rootChart _ _ _ _ hJ' hph' hx)
      (by rw [σ.symm_apply_apply]; exact root_mem_rootChart _ _ _ _ e he hs' hph')
    intro x hx
    refine ⟨σ.symm x, h ⟨x, hx, rfl⟩, ?_⟩
    show σ (σ.symm x) = x
    exact σ.apply_symm_apply x

theorem exists_ideal_autImage_image (K : IntermediateField k E) (σ : E ≃ₐ[K] E) (B' : Subalgebra k E) (J' : Set E)
    (h : ∃ I' : Ideal B', J' = idealSet I') : ∃ I : Ideal (autImage K σ B'), σ '' J' = idealSet I := by
  obtain ⟨I', rfl⟩ := h
  let f := (σ.toAlgHom.restrictScalars k).subalgebraMap B'
  have hf : Function.Surjective f := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  refine ⟨I'.map f, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨f y, Ideal.mem_map_of_mem f hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).1 hz
    exact ⟨y, ⟨y, hy, rfl⟩, rfl⟩

end Foliation.AllRanks.Global.Stages
