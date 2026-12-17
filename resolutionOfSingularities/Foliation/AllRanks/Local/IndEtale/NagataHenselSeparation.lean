import Foliation.AllRanks.Local.IndEtale.NagataTraceDualIdempotent

universe u

namespace Foliation.AllRanks.Local.IndEtale

open Polynomial IsLocalRing

variable {A R Ω K L : Type u} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Field Ω] [Field K] [Field L]
  [Algebra A R] [Algebra R Ω] [Algebra A Ω] [IsScalarTower A R Ω] [Algebra A K] [IsFractionRing A K] [Algebra K Ω]
  [IsScalarTower A K Ω] [Algebra K L] [Algebra A L] [IsScalarTower A K L] (ι : L →ₐ[K] Ω)

noncomputable def normalisationEmbedding (R : Type u) [CommRing R] [Algebra A R] [Algebra R Ω] [IsScalarTower A R Ω] (τ : L →ₐ[K] Ω) :
    integralClosure A L →+* integralClosure R Ω where
  toFun b := ⟨τ b, (IsIntegral.map (τ.restrictScalars A) b.2).tower_top⟩
  map_one' := Subtype.ext (_root_.map_one τ)
  map_mul' _ _ := Subtype.ext (_root_.map_mul τ _ _)
  map_zero' := Subtype.ext (_root_.map_zero τ)
  map_add' _ _ := Subtype.ext (_root_.map_add τ _ _)

theorem normalisationEmbedding_algebraMap (τ : L →ₐ[K] Ω) (a : A) :
    normalisationEmbedding R τ (algebraMap A (integralClosure A L) a) = algebraMap R (integralClosure R Ω) (algebraMap A R a) :=
  Subtype.ext (embedding_algebraMap_comm (R := R) τ a)

set_option maxHeartbeats 400000 in

theorem exists_hensel_separating_element [IsIntegrallyClosed A] [IsLocalRing R] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsAlgClosed Ω] (hinj : Function.Injective (algebraMap R Ω)) (𝔐 : Ideal (integralClosure R Ω)) [𝔐.IsPrime]
    (h𝔐 : 𝔐.comap (algebraMap R _) = maximalIdeal R) (H : Subalgebra A R) [HenselianLocalRing H]
    (hdom : ∀ h : H, h ∈ maximalIdeal H ↔ (h : R) ∈ maximalIdeal R) (b : integralClosure A L) {r : R}
    (hr : algebraMap R Ω r = ι b) (h0 : normalisationEmbedding R ι b ∈ 𝔐) (h1 : ∀ τ : L →ₐ[K] Ω, τ ≠ ι → normalisationEmbedding R τ b - 1 ∈ 𝔐) :
    r ∈ H := by
  classical
  haveI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 (by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K))
  have hmem : ∀ x : R, algebraMap R (integralClosure R Ω) x ∈ 𝔐 ↔ x ∈ maximalIdeal R := fun x => by
    rw [← h𝔐]; rfl
  have hrb : algebraMap R (integralClosure R Ω) r = normalisationEmbedding R ι b := Subtype.ext hr
  have hrm : r ∈ maximalIdeal R := (hmem r).1 (hrb ▸ h0)
  set p := minpoly A (b : L) with hp
  have hpm : p.Monic := minpoly.monic b.2
  have hpK : minpoly K (b : L) = p.map (algebraMap A K) := minpoly.isIntegrallyClosed_eq_field_fractions' K b.2
  have hΩ : p.map (algebraMap A Ω) = (minpoly K (b : L)).map (algebraMap K Ω) := by
    rw [hpK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hev : ∀ f : A[X], algebraMap R Ω ((f.map (algebraMap A R)).eval r) = (f.map (algebraMap A Ω)).eval (ι b) := by
    intro f
    rw [eval_map, hom_eval₂, ← IsScalarTower.algebraMap_eq, hr, eval_map]
  have hrootΩ : (p.map (algebraMap A Ω)).eval (ι b) = 0 := by
    rw [hΩ, eval_map, ← aeval_def, aeval_algHom_apply, minpoly.aeval, _root_.map_zero]
  have hroot : (p.map (algebraMap A R)).eval r = 0 := hinj (by rw [hev, hrootΩ, _root_.map_zero])
  have hmo : (p.map (algebraMap A Ω)).Monic := hpm.map _
  have hrs : ι b ∈ (p.map (algebraMap A Ω)).roots := (mem_roots hmo.ne_zero).2 hrootΩ
  have hnd : (p.map (algebraMap A Ω)).roots.Nodup := by
    rw [hΩ]; exact nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K (b : L)))
  have hder : (p.map (algebraMap A R)).derivative.eval r ∉ maximalIdeal R := by
    intro hin
    have e : algebraMap R Ω ((p.map (algebraMap A R)).derivative.eval r) =
        (((p.map (algebraMap A Ω)).roots.erase (ι b)).map (ι b - ·)).prod := by
      rw [derivative_map, hev, ← derivative_map]
      exact (IsAlgClosed.splits _).eval_root_derivative hmo hrs
    have hT : (((p.map (algebraMap A Ω)).roots.erase (ι b)).map (ι b - ·)).prod ∈
        𝔐.primeCompl.map (integralClosure R Ω).val := by
      refine Submonoid.multiset_prod_mem _ _ fun z hz => ?_
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨hne, hβr⟩ := (hnd.mem_erase_iff).1 hβ
      have hβ2 : β ∈ (minpoly K (b : L)).rootSet Ω := by
        rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)), aeval_def, ← eval_map, ← hΩ]
        exact (mem_roots hmo.ne_zero).1 hβr
      rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hβ2
      obtain ⟨τ, rfl⟩ := hβ2
      have hτ : τ ≠ ι := fun h => hne (by rw [h])
      refine ⟨normalisationEmbedding R ι b - normalisationEmbedding R τ b, fun hc => ?_, rfl⟩
      have : (1 : integralClosure R Ω) = normalisationEmbedding R ι b - (normalisationEmbedding R ι b - normalisationEmbedding R τ b) - (normalisationEmbedding R τ b - 1) := by ring
      exact (Ideal.ne_top_iff_one 𝔐).1 Ideal.IsPrime.ne_top'
        (this ▸ 𝔐.sub_mem (𝔐.sub_mem h0 hc) (h1 τ hτ))
    obtain ⟨z, hz, hze⟩ := hT
    have : z = algebraMap R _ ((p.map (algebraMap A R)).derivative.eval r) := Subtype.ext (hze.trans e.symm)
    exact hz (this ▸ (hmem _).2 hin)
  have hcoe : ∀ (f : A[X]) (x : H), (((f.map (algebraMap A H)).eval x : H) : R) = (f.map (algebraMap A R)).eval (x : R) := by
    intro f x
    rw [eval_map, eval_map]
    exact hom_eval₂ f (algebraMap A H) H.val.toRingHom x
  have hsub : ∀ f : R[X], f.eval r - f.eval 0 ∈ maximalIdeal R := fun f =>
    Ideal.mem_of_dvd _ (sub_dvd_eval_sub r 0 f) (by simpa using hrm)
  obtain ⟨a, ha, ham⟩ := HenselianLocalRing.is_henselian (p.map (algebraMap A H)) (hpm.map _) 0
    ((hdom _).2 (by
      rw [hcoe]
      have := hsub (p.map (algebraMap A R))
      rw [hroot, zero_sub] at this
      exact (neg_mem_iff).1 this))
    (by
      by_contra hu
      have h2 := (hdom _).1 hu
      rw [derivative_map, hcoe, ← derivative_map] at h2
      have h3 := (maximalIdeal R).add_mem (hsub (p.map (algebraMap A R)).derivative) h2
      rw [ZeroMemClass.coe_zero, sub_add_cancel] at h3
      exact hder h3)
  have haR : (p.map (algebraMap A R)).eval (a : R) = 0 := by rw [← hcoe, ha.eq_zero]; rfl
  have ham' : (a : R) ∈ maximalIdeal R := by simpa using (hdom _).1 ham
  have : r = a := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hroot haR
    ((maximalIdeal R).sub_mem hrm ham') (not_not.1 hder)
  rw [this]; exact a.2

set_option maxHeartbeats 400000 in
theorem mem_of_embeddingIdempotent [IsIntegrallyClosed A] [IsIntegrallyClosed R] [IsLocalRing R] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsAlgClosed Ω] [DecidableEq (L →ₐ[K] Ω)] (hinj : Function.Injective (algebraMap R Ω))
    (hLR : ∀ y : L, ∃ α β : R, β ≠ 0 ∧ ι y * algebraMap R Ω β = algebraMap R Ω α)
    (hres : ∀ r : R, ∃ c : A, r - algebraMap A R c ∈ maximalIdeal R) (H : Subalgebra A R) [HenselianLocalRing H]
    (hdom : ∀ h : H, h ∈ maximalIdeal H ↔ (h : R) ∈ maximalIdeal R) {g : L} {g0 : R} (hg : algebraMap R Ω g0 = ι g)
    {m : ℕ} (a : Fin m → R) (s : Fin m → L) (hs : ∀ i, IsIntegral A (s i) ∧ IsIntegral A (s i * g))
    (hid : ∀ τ : L →ₐ[K] Ω, ∑ i, algebraMap R Ω (a i) * τ (s i) = if τ = ι then 1 else 0) : g0 ∈ H := by
  classical
  haveI : FaithfulSMul R (integralClosure R Ω) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun x y h =>
    hinj (congrArg Subtype.val h)
  obtain ⟨𝔐, h𝔐m, h𝔐⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure R Ω) (maximalIdeal R)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective R _)]; exact bot_le)
  have hmem : ∀ x : R, algebraMap R (integralClosure R Ω) x ∈ 𝔐 ↔ x ∈ maximalIdeal R := fun x => by
    rw [← h𝔐]; rfl
  choose ρ hρ using fun b : integralClosure A L => mem_range_of_isIntegral_over_base ι hinj hLR b.2
  have hρ' : ∀ b, algebraMap R (integralClosure R Ω) (ρ b) = normalisationEmbedding R ι b := fun b => Subtype.ext (hρ b)
  let sB : Fin m → integralClosure A L := fun i => ⟨s i, (hs i).1⟩
  have hid' : ∀ τ : L →ₐ[K] Ω, ∑ i, algebraMap R (integralClosure R Ω) (a i) * normalisationEmbedding R τ (sB i) =
      if τ = ι then 1 else 0 := fun τ => Subtype.ext (by
    have := hid τ
    split_ifs at this ⊢ <;> (push_cast; exact this))
  have hone : (1 : integralClosure R Ω) ∉ 𝔐 := (Ideal.ne_top_iff_one 𝔐).1 h𝔐m.ne_top
  have hc : ∀ b : integralClosure A L, ∃ c : A, normalisationEmbedding R ι (b - algebraMap A _ c) ∈ 𝔐 := fun b => by
    obtain ⟨c, hc⟩ := hres (ρ b)
    exact ⟨c, by rw [_root_.map_sub, normalisationEmbedding_algebraMap, ← hρ', ← _root_.map_sub]; exact (hmem _).2 hc⟩
  have hmA : ((maximalIdeal R).comap (algebraMap A R)).IsMaximal := by
    have := RingHom.ker_isMaximal_of_surjective ((residue R).comp (algebraMap A R)) fun x => by
      obtain ⟨r, rfl⟩ := residue_surjective x
      obtain ⟨c, hc⟩ := hres r
      exact ⟨c, ((Ideal.Quotient.eq).2 hc).symm⟩
    rwa [← RingHom.comap_ker, ker_residue] at this
  have hf : ∀ τ : L →ₐ[K] Ω, τ ≠ ι → ∃ f : integralClosure A L, normalisationEmbedding R τ f ∈ 𝔐 ∧ normalisationEmbedding R ι f - 1 ∈ 𝔐 := by
    intro τ hτ
    have hmax : (𝔐.comap (normalisationEmbedding R τ : integralClosure A L →+* _)).IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) _ ?_
      convert hmA using 1
      ext x
      rw [Ideal.mem_comap, Ideal.mem_comap, normalisationEmbedding_algebraMap, hmem, Ideal.mem_comap]
    choose c hcs using fun i => hc (sB i)
    obtain ⟨i, hi⟩ : ∃ i, normalisationEmbedding R τ (sB i - algebraMap A _ (c i)) ∉ 𝔐 := by
      by_contra hall
      push Not at hall
      apply hone
      have e : (1 : integralClosure R Ω) =
          ∑ i, algebraMap R _ (a i) * normalisationEmbedding R ι (sB i - algebraMap A _ (c i)) -
            ∑ i, algebraMap R _ (a i) * normalisationEmbedding R τ (sB i - algebraMap A _ (c i)) := by
        simp only [_root_.map_sub, normalisationEmbedding_algebraMap, mul_sub, Finset.sum_sub_distrib, hid', if_neg hτ, if_true]
        ring
      rw [e]
      exact 𝔐.sub_mem (𝔐.sum_mem fun i _ => 𝔐.mul_mem_left _ (hcs i)) (𝔐.sum_mem fun i _ => 𝔐.mul_mem_left _ (hall i))
    obtain ⟨y, f, hf, he⟩ := hmax.exists_inv hi
    refine ⟨f, hf, ?_⟩
    have : normalisationEmbedding R ι f - 1 = -(normalisationEmbedding R ι y * normalisationEmbedding R ι (sB i - algebraMap A _ (c i))) := by
      rw [← _root_.map_one (normalisationEmbedding R ι : integralClosure A L →+* _), ← he, _root_.map_add, _root_.map_mul]; ring
    rw [this]; exact 𝔐.neg_mem (𝔐.mul_mem_left _ (hcs i))
  obtain ⟨f, hf1, hf0⟩ : ∃ f : integralClosure A L, normalisationEmbedding R ι f - 1 ∈ 𝔐 ∧ ∀ τ : L →ₐ[K] Ω, τ ≠ ι → normalisationEmbedding R τ f ∈ 𝔐 := by
    suffices h : ∀ T : Finset (L →ₐ[K] Ω), ∃ f : integralClosure A L, normalisationEmbedding R ι f - 1 ∈ 𝔐 ∧
        ∀ τ ∈ T, τ ≠ ι → normalisationEmbedding R τ f ∈ 𝔐 by
      obtain ⟨f, h1, h2⟩ := h Finset.univ
      exact ⟨f, h1, fun τ => h2 τ (Finset.mem_univ τ)⟩
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by simp, fun τ h => absurd h (Finset.notMem_empty τ)⟩
    | insert σ T _ ih =>
      obtain ⟨f, h1, h2⟩ := ih
      by_cases hσ : σ = ι
      · exact ⟨f, h1, fun τ hτ hne => h2 τ ((Finset.mem_insert.1 hτ).resolve_left (hσ ▸ hne)) hne⟩
      · obtain ⟨f', h3, h4⟩ := hf σ hσ
        refine ⟨f * f', ?_, fun τ hτ hne => ?_⟩
        · have : normalisationEmbedding R ι (f * f') - 1 = (normalisationEmbedding R ι f - 1) * normalisationEmbedding R ι f' + (normalisationEmbedding R ι f' - 1) := by rw [_root_.map_mul]; ring
          rw [this]; exact 𝔐.add_mem (𝔐.mul_mem_right _ h1) h4
        · rw [_root_.map_mul]
          rcases Finset.mem_insert.1 hτ with rfl | hτ
          · exact 𝔐.mul_mem_left _ h3
          · exact 𝔐.mul_mem_right _ (h2 τ hτ hne)
  have hdiv : ∀ u : R, u ∈ H → u ∉ maximalIdeal R → ∀ x : R, u * x ∈ H → x ∈ H := by
    intro u hu hum x hx
    obtain ⟨v, hv⟩ := (not_not.1 (fun h => hum ((hdom ⟨u, hu⟩).1 h)) : IsUnit (⟨u, hu⟩ : H)).exists_left_inv
    have hv' : (v : R) * u = 1 := congrArg Subtype.val hv
    have : x = v * (u * x) := by rw [← mul_assoc, hv', one_mul]
    rw [this]; exact H.mul_mem v.2 hx
  have hsim : ∀ n : integralClosure A L, normalisationEmbedding R ι n ∈ 𝔐 → ρ f * ρ n + (1 - ρ f) ∈ H := by
    intro n hn
    refine exists_hensel_separating_element ι hinj 𝔐 h𝔐 H hdom (f * n + (1 - f)) ?_ ?_ fun τ hτ => ?_
    · rw [_root_.map_add, _root_.map_mul, _root_.map_sub, _root_.map_one, hρ, hρ]; push_cast; rw [_root_.map_add, _root_.map_mul, _root_.map_sub, _root_.map_one]
    · rw [_root_.map_add, _root_.map_mul, _root_.map_sub, _root_.map_one]
      exact 𝔐.add_mem (𝔐.mul_mem_left _ hn) (by rw [← neg_sub]; exact 𝔐.neg_mem hf1)
    · have : normalisationEmbedding R τ (f * n + (1 - f)) - 1 = normalisationEmbedding R τ f * (normalisationEmbedding R τ n - 1) := by
        rw [_root_.map_add, _root_.map_mul, _root_.map_sub, _root_.map_one]; ring
      rw [this]; exact 𝔐.mul_mem_right _ (hf0 τ hτ)
  have hρ0 : ρ 0 = 0 := hinj (by rw [hρ]; simp)
  have hfH : ρ f ∈ H := by
    have := hsim 0 (by simp)
    rw [hρ0, mul_zero, zero_add] at this
    simpa using H.sub_mem H.one_mem this
  have hfu : ρ f ∉ maximalIdeal R := fun h => hone (by
    have := 𝔐.sub_mem ((hmem _).2 h) hf1
    rwa [hρ', sub_sub_cancel] at this)
  have hall : ∀ b, ρ b ∈ H := by
    intro b
    obtain ⟨c, hc⟩ := hc b
    have h1 := hdiv _ hfH hfu (ρ (b - algebraMap A _ c))
      (by simpa using H.sub_mem (hsim _ hc) (H.sub_mem H.one_mem hfH))
    have e : ρ b = ρ (b - algebraMap A _ c) + algebraMap A R c :=
      FaithfulSMul.algebraMap_injective R (integralClosure R Ω) (by
        rw [_root_.map_add, hρ', hρ', _root_.map_sub, normalisationEmbedding_algebraMap, sub_add_cancel])
    rw [e]; exact H.add_mem h1 (H.algebraMap_mem c)
  obtain ⟨i, hi⟩ : ∃ i, ρ (sB i) ∉ maximalIdeal R := by
    by_contra h
    push Not at h
    apply hone
    have := hid' ι
    rw [if_pos rfl] at this
    rw [← this]
    exact 𝔐.sum_mem fun i _ => 𝔐.mul_mem_left _ (hρ' _ ▸ (hmem _).2 (h i))
  refine hdiv _ (hall _) hi g0 ?_
  have e : ρ (sB i) * g0 = ρ ⟨s i * g, (hs i).2⟩ := hinj (by rw [_root_.map_mul, hρ, hρ, hg, ← _root_.map_mul])
  rw [e]; exact hall _

end Foliation.AllRanks.Local.IndEtale
