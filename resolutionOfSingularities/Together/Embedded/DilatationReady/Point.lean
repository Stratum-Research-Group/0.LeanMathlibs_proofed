import Mathlib
import Desingularization.Statements
import Desingularization.KummerCovers.RegularLocalRingDomain
import Together.Embedded.ELeaves
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.PLeaves.Snc
import Together.Embedded.DilatationReady.Tensor
import Together.Embedded.DilatationReady.Generization
import Together.Embedded.DilatationReady.Stalks

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.DilatationPoint

open Desingularization Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
open Together.Embedded.DilatationStalks

theorem dilatationReadyAt_of_point {M : Scheme.{u}} {E X Z : Closeds M} (hset : EmbeddedSetting M E X Z)
    {Φ : M.IdealSheafData} (hmin : HasMinorsProperty X Φ)
    {Y M₂ : Scheme.{u}} [IsLocallyNoetherian M₂] (π : M₂ ⟶ M) (j : Y ⟶ M₂) [IsClosedImmersion j]
    (hiso : IsIso (π ∣_ complOpens Z))
    (hrange : Set.range j.base = (strictTransformCloseds π X Z : Set M₂))
    (hregY : IsRegular Y)
    (hinvZ : ∀ y, IsInvertibleAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap (j ≫ π)) y)
    (hinvΦ : ∀ y, IsInvertibleAt (Φ.comap (j ≫ π)) y)
    (hmon : ∀ y, (j ≫ π).base y ∈ (Z : Set M) → XSideMonomialAt E Z Φ (j ≫ π) y)
    (y : Y) (hyZ : (j ≫ π).base y ∈ (Z : Set M)) (k h : ℕ)
    (U₂ : M₂.affineOpens) (hyU : j.base y ∈ U₂.1) (s₂ : Γ(M₂, U₂.1))
    (hs₂ : s₂ ∈ nonZeroDivisors Γ(M₂, U₂.1))
    (hσ : ((Scheme.IdealSheafData.vanishingIdeal Z).comap π).ideal U₂ = Ideal.span {s₂})
    (hk : Ideal.span {s₂ ^ k} * (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)).ideal U₂ ≤
      ((Scheme.IdealSheafData.vanishingIdeal X).comap π).ideal U₂)
    (hΦh : idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap (j ≫ π)) y ^ h ≤ idealAt (Φ.comap (j ≫ π)) y)
    (hb : ∀ (e : ℕ) (x : Fin e → Y.presheaf.stalk y) (a : Fin e → ℕ) (h' : ℕ) (U : M.affineOpens)
      (hU : (j ≫ π).base y ∈ U.1) (n : ℕ) (f : Fin n → Γ(M, U.1)) (S : Finset (Fin n))
      (b : Fin n → Fin e → ℕ) (ι : Fin n → Option (Fin e)),
      IsRegularSystemOfParameters (Y.presheaf.stalk y) e x →
      idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap (j ≫ π)) y = Ideal.span {∏ i, x i ^ a i} →
      IsRegularSystemOfParameters (M.presheaf.stalk ((j ≫ π).base y)) n
        (fun l => M.presheaf.germ U.1 ((j ≫ π).base y) hU (f l)) →
      (Scheme.IdealSheafData.vanishingIdeal E).ideal U = Ideal.span {∏ l ∈ S, f l} →
      (∀ l ∈ S, ∃ v : Y.presheaf.stalk y, IsUnit v ∧
        ((j ≫ π).stalkMap y).hom (M.presheaf.germ U.1 ((j ≫ π).base y) hU (f l)) =
          v * (∏ i, x i ^ b l i) * (ι l).elim 1 x) →
      (∀ l ∈ S, b l ≤ h' • a) → ∀ l ∈ S, b l ≤ h • a) :
    DilatationReadyAt E X Z π k h (j.base y) := by
  classical

  set w := j.base y with hw
  set σ := (Scheme.IdealSheafData.vanishingIdeal Z).comap π with hσdef
  set 𝓘 := Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z) with h𝓘def
  set I₂ := (Scheme.IdealSheafData.vanishingIdeal X).comap π with hI₂def
  set κ := (j.stalkMap y).hom with hκdef
  set ψ := (π.stalkMap w).hom with hψdef
  haveI : ∀ y', IsRegularLocalRing (Y.presheaf.stalk y') := hregY
  haveI : IsDomain (Y.presheaf.stalk y) := isDomain_of_isRegularLocalRing _
  haveI : ∀ y', IsDomain (Y.presheaf.stalk y') := fun y' => isDomain_of_isRegularLocalRing _
  haveI : AlgebraicGeometry.IsReduced Y := isReduced_of_isReduced_stalk Y
  have hτ : ((j ≫ π).stalkMap y).hom = κ.comp ψ := by
    rw [Scheme.Hom.stalkMap_comp]; rfl
  have hker : RingHom.ker κ = idealAt 𝓘 w :=
    ker_stalkMap_eq_idealAt j (strictTransformCloseds π X Z) hrange.symm y
  have hsurj : Function.Surjective κ := j.stalkMap_surjective y
  haveI hpprime : (idealAt 𝓘 w).IsPrime := hker ▸ RingHom.ker_isPrime κ
  set s := M₂.presheaf.germ U₂.1 w hyU s₂ with hsdef
  have hidσ : idealAt σ w = Ideal.span {s} := by
    rw [Together.Embedded.idealAt_eq_map_germ σ U₂ w hyU, hσ, Ideal.map_span, Set.image_singleton]
  have hsnzd : s ∈ nonZeroDivisors (M₂.presheaf.stalk w) := by
    let := M₂.presheaf.algebra_section_stalk (⟨w, hyU⟩ : U₂.1)
    have := U₂.2.isLocalization_stalk ⟨w, hyU⟩
    exact IsLocalization.map_nonZeroDivisors_le (U₂.2.primeIdealOf ⟨w, hyU⟩).asIdeal.primeCompl
      (M₂.presheaf.stalk w) ⟨s₂, hs₂, rfl⟩
  have hσY : idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap (j ≫ π)) y = Ideal.span {κ s} := by
    rw [Scheme.IdealSheafData.comap_comp, idealAt_comap, hidσ, Ideal.map_span, Set.image_singleton]
  have hκs : κ s ≠ 0 := by
    obtain ⟨f0, hf0, hf0e⟩ := hinvZ y
    intro h0
    rw [hσY, h0, Ideal.span_singleton_eq_bot.mpr rfl] at hf0e
    exact nonZeroDivisors.ne_zero hf0 (Ideal.span_singleton_eq_bot.mp hf0e.symm)
  have hsp : s ∉ idealAt 𝓘 w := fun hs => hκs (by rw [← RingHom.mem_ker, hker]; exact hs)
  have hI₂le : I₂ ≤ 𝓘 := by
    rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    intro z hz
    rw [hI₂def, Scheme.IdealSheafData.support_comap]
    have hXs : (X : Set M) ⊆ (Scheme.IdealSheafData.vanishingIdeal X).support :=
      Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mpr le_rfl
    refine hXs ?_
    have : (strictTransformCloseds π X Z : Set M₂) ⊆ π.base ⁻¹' (X : Set M) :=
      closure_minimal (fun z hz => hz.1) (X.2.preimage π.base.hom.continuous)
    exact this hz
  have hI'p : idealAt I₂ w ≤ idealAt 𝓘 w := by
    rw [Together.Embedded.idealAt_eq_map_germ I₂ U₂ w hyU, Together.Embedded.idealAt_eq_map_germ 𝓘 U₂ w hyU]
    exact Ideal.map_mono (hI₂le U₂)
  have hkw : Ideal.span {s ^ k} * idealAt 𝓘 w ≤ idealAt I₂ w := by
    rw [Together.Embedded.idealAt_eq_map_germ I₂ U₂ w hyU, Together.Embedded.idealAt_eq_map_germ 𝓘 U₂ w hyU]
    have := Ideal.map_mono (f := (M₂.presheaf.germ U₂.1 w hyU).hom) hk
    rwa [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow] at this
  have hSTX : (strictTransformCloseds π X Z : Set M₂) ⊆ π.base ⁻¹' (X : Set M) :=
    closure_minimal (fun z hz => hz.1) (X.2.preimage π.base.hom.continuous)
  have hx₀X : π.base w ∈ (X : Set M) := hSTX (hrange ▸ ⟨y, rfl⟩ : j.base y ∈ _)
  letI alg : Algebra (M.presheaf.stalk (π.base w)) (Y.presheaf.stalk y) := (κ.comp ψ).toAlgebra
  have halg : algebraMap (M.presheaf.stalk (π.base w)) (Y.presheaf.stalk y) = κ.comp ψ := rfl
  have hloc : IsLocalHom (algebraMap (M.presheaf.stalk (π.base w)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (κ.comp ψ))
  have hmapκ : (idealAt I₂ w).map κ = ⊥ := by
    rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_bot, ← RingHom.mem_ker, hker]
    exact hI'p hr
  have hkill : ∀ a ∈ idealAt (Scheme.IdealSheafData.vanishingIdeal X) (π.base w),
      algebraMap (M.presheaf.stalk (π.base w)) (Y.presheaf.stalk y) a = 0 := by
    intro a ha
    have h1 : ψ a ∈ idealAt I₂ w := by rw [hI₂def, idealAt_comap]; exact Ideal.mem_map_of_mem _ ha
    show κ (ψ a) = 0
    rw [← RingHom.mem_ker, hker]
    exact hI'p h1
  obtain ⟨μ', hμ'nzd, hμ'⟩ := hinvΦ y
  have hμ'0 : μ' ≠ 0 := nonZeroDivisors.ne_zero hμ'nzd
  have hΦY : idealAt (Φ.comap (j ≫ π)) y = Ideal.map (algebraMap (M.presheaf.stalk (π.base w)) (Y.presheaf.stalk y))
      (idealAt Φ (π.base w)) := by
    rw [Scheme.IdealSheafData.comap_comp, idealAt_comap, idealAt_comap, Ideal.map_map]; rfl
  have hmapΦ : Ideal.map (algebraMap (M.presheaf.stalk (π.base w)) (Y.presheaf.stalk y))
      (idealAt Φ (π.base w)) = Ideal.span {μ'} := by
    rw [← hΦY, hμ']
  obtain ⟨c, d, yv, g, P, hP, μ, b, hgen, hPker, hdim, hΦμ, hrel⟩ :=
    hmin _ hx₀X (Y.presheaf.stalk y) hloc hkill μ' hμ'0 hmapΦ
  set bt : Fin d → Fin c → M₂.presheaf.stalk w := fun i jj => Function.surjInv hsurj (b i jj) with hbtdef
  have hbt : ∀ i jj, κ (bt i jj) = b i jj := fun i jj => Function.surjInv_eq hsurj _
  set yb : Fin c → M₂.presheaf.stalk w := fun jj => ψ (yv jj) with hybdef
  set t : Fin d → M₂.presheaf.stalk w := fun i => ψ (g i) + ∑ jj, bt i jj * ψ (yv jj) with htdef
  have hI'gen : idealAt I₂ w = Ideal.span (Set.range yb ∪ Set.range t) := by
    rw [hI₂def, idealAt_comap, ← hgen, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨r, hr | hr, rfl⟩
      · obtain ⟨jj, rfl⟩ := hr
        exact Ideal.subset_span (Or.inl ⟨jj, rfl⟩)
      · obtain ⟨i, rfl⟩ := hr
        have e1 : ψ (g i) = t i - ∑ jj, bt i jj * yb jj := by simp [htdef, hybdef]
        rw [SetLike.mem_coe, e1]
        exact Ideal.sub_mem _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
          (Ideal.sum_mem _ fun jj _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨jj, rfl⟩)))
    · rw [Ideal.span_le]
      rintro _ (⟨jj, rfl⟩ | ⟨i, rfl⟩)
      · exact Ideal.subset_span ⟨_, Or.inl ⟨jj, rfl⟩, rfl⟩
      · exact Ideal.add_mem _ (Ideal.subset_span ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩)
          (Ideal.sum_mem _ fun jj _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, Or.inl ⟨jj, rfl⟩, rfl⟩))
  have hsh : ∃ β : M₂.presheaf.stalk w, s ^ h - ψ μ * β ∈ idealAt 𝓘 w := by
    have h1 : κ s ^ h ∈ Ideal.span {algebraMap _ (Y.presheaf.stalk y) μ} := by
      apply hΦμ
      rw [← hΦY]
      apply hΦh
      rw [hσY]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) h
    obtain ⟨βB, hβB⟩ := Ideal.mem_span_singleton'.mp h1
    refine ⟨Function.surjInv hsurj βB, ?_⟩
    rw [← hker, RingHom.mem_ker, map_sub, map_pow, map_mul, Function.surjInv_eq hsurj, ← hβB, halg,
      RingHom.comp_apply, mul_comm, sub_self]
  obtain ⟨β, hβ⟩ := hsh
  have hst : ∀ i, s ^ h * t i ∈ idealAt 𝓘 w * idealAt I₂ w := by
    intro i
    have hT := DilatationReady.mul_mem_mul_of_smul_tmul_eq_zero ψ κ hsurj halg.symm
      (idealAt (Scheme.IdealSheafData.vanishingIdeal X) (π.base w)) yv g μ b bt hbt hrel i
    have hti : t i ∈ idealAt I₂ w := hI'gen ▸ Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have e2 : s ^ h * t i = β * (ψ μ * t i) + (s ^ h - ψ μ * β) * t i := by ring
    rw [e2]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_mul hβ hti)
    have e3 : (idealAt (Scheme.IdealSheafData.vanishingIdeal X) (π.base w)).map ψ = idealAt I₂ w := by
      rw [hI₂def, idealAt_comap]
    rw [← hker, ← e3]
    convert hT using 2
  haveI : P.IsPrime := hP.1.1
  have hPle : P ≤ (idealAt 𝓘 w).comap ψ := by
    intro a ha
    rw [Ideal.mem_comap, ← hker, RingHom.mem_ker]
    exact hPker a ha
  obtain ⟨hregp, hdimle⟩ := DilatationReady.regular_and_dim_le π Z hiso hset.2.1 w s hidσ (idealAt 𝓘 w) hsp P hPle
  have hm := Together.Embedded.DilatationAlg.maximalIdeal_eq_span_of_data (idealAt 𝓘 w) (idealAt I₂ w) s hsp k h
    hI'p hkw yb t hI'gen hst
  have hdimc : (c : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime (idealAt 𝓘 w)) := by
    refine le_antisymm (hdim.le.trans hdimle) ?_
    rw [← (isRegularLocalRing_iff _).mp hregp, hm]
    have h1 := Submodule.spanFinrank_span_le_encard (R := Localization.AtPrime (idealAt 𝓘 w))
      (Set.range (fun jj => algebraMap (M₂.presheaf.stalk w) (Localization.AtPrime (idealAt 𝓘 w)) (yb jj)))
    have h2 : (Set.range (fun jj => algebraMap (M₂.presheaf.stalk w) (Localization.AtPrime (idealAt 𝓘 w))
        (yb jj))).encard ≤ c := by
      rw [← Set.image_univ]
      exact (Set.encard_image_le _ _).trans (by simp)
    have h3 : (Submodule.spanFinrank (Ideal.span (Set.range (fun jj => algebraMap (M₂.presheaf.stalk w)
        (Localization.AtPrime (idealAt 𝓘 w)) (yb jj))))) ≤ c := by exact_mod_cast h1.trans h2
    exact_mod_cast h3
  obtain ⟨e, x', a, h', hx', hσa, hΦh', U, hU, n, f, S, b', ι, hf, hE, hrelE, hb'le, hιa, hιinj⟩ := hmon y hyZ
  have hbfin := hb e x' a h' U hU n f S b' ι hx' hσa hf hE hrelE hb'le
  set x : Fin e → M₂.presheaf.stalk w := fun i => Function.surjInv hsurj (x' i) with hxdef
  have hκx : ∀ i, κ (x i) = x' i := fun i => Function.surjInv_eq hsurj _
  have hκδ : ∀ o : Option (Fin e), κ (o.elim 1 x) = o.elim 1 x' := by
    intro o; cases o with
    | none => exact map_one κ
    | some i => exact hκx i
  have hκprod : ∀ bb : Fin e → ℕ, κ (∏ i, x i ^ bb i) = ∏ i, x' i ^ bb i := by
    intro bb; rw [map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hκx]
  haveI : IsLocalRing (M₂.presheaf.stalk w ⧸ idealAt 𝓘 w) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let eq : (M₂.presheaf.stalk w ⧸ idealAt 𝓘 w) ≃+* Y.presheaf.stalk y :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have heq : ∀ r, eq (Ideal.Quotient.mk _ r) = κ r := fun r => rfl
  have hmk : ∀ r r' : M₂.presheaf.stalk w, κ r = κ r' → Ideal.Quotient.mk (idealAt 𝓘 w) r = Ideal.Quotient.mk _ r' := by
    intro r r' hrr
    rw [Ideal.Quotient.eq, ← hker, RingHom.mem_ker, map_sub, hrr, sub_self]
  have hrsp : IsRegularSystemOfParameters (M₂.presheaf.stalk w ⧸ idealAt 𝓘 w) e
      (fun i => Ideal.Quotient.mk _ (x i)) := by
    have := Together.Embedded.snc_isRegularSystemOfParameters_map_ringEquiv eq.symm hx'
    convert this using 2 with i
    apply eq.injective
    rw [RingEquiv.apply_symm_apply, heq, hκx]
  have hassoc : Associated (κ s) (∏ i, x' i ^ a i) := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← hσY, hσa]
  obtain ⟨u₀, hu₀⟩ := hassoc
  set u := Function.surjInv hsurj (↑u₀⁻¹ : Y.presheaf.stalk y) with hudef
  have hκu : κ u = ↑u₀⁻¹ := Function.surjInv_eq hsurj _
  have hunit : IsUnit (Ideal.Quotient.mk (idealAt 𝓘 w) u) := by
    rw [← MulEquiv.isUnit_map eq, heq, hκu]
    exact Units.isUnit _
  have hsmk : Ideal.Quotient.mk (idealAt 𝓘 w) s = Ideal.Quotient.mk _ (u * ∏ i, x i ^ a i) := by
    apply hmk
    rw [map_mul, hκu, hκprod, ← hu₀, mul_comm (κ s), ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨s, hsnzd, hidσ, hsp, hpprime, hI'p, hkw, c, d, yb, t, hI'gen, hst, ⟨hregp, hdimc⟩,
    e, x, a, u, hrsp, hunit, hsmk, U, hU, n, f, S, b', ι, hf, hE, ?_, hbfin, hιa, hιinj⟩
  intro l hl
  obtain ⟨v, hv, hvrel⟩ := hrelE l hl
  refine ⟨Function.surjInv hsurj v, isUnit_of_map_unit κ _ (by rw [Function.surjInv_eq hsurj]; exact hv), ?_⟩
  apply hmk
  have h1 : κ (ψ (M.presheaf.germ U.1 (π.base w) hU (f l))) =
      ((j ≫ π).stalkMap y).hom (M.presheaf.germ U.1 ((j ≫ π).base y) hU (f l)) := by
    rw [hτ]; rfl
  rw [h1, hvrel, map_mul, map_mul, Function.surjInv_eq hsurj, hκprod, hκδ]

end Together.Embedded.DilatationPoint
