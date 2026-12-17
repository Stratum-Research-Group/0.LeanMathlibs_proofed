import LargeCharacteristic.LocalInvariant.BaseChange
import LargeCharacteristic.Mixed.LogGerm.Defs
import LargeCharacteristic.Mixed.LogGerm.BaseChangeFlat
import LargeCharacteristic.Mixed.LogGerm.BaseChangePatched
import LargeCharacteristic.Mixed.LogGerm.TayFlat
import LargeCharacteristic.LocalInvariant.AdmissibleFacts
import LargeCharacteristic.Excellent.Generic
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Foundations.DerivationCompletion
import LargeCharacteristic.Invariant.SepParamFinite

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

open scoped TensorProduct

namespace LargeCharacteristic.Mixed

theorem logBaseChangeQuot_quotientMap_flat {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B)
    (hθ : θ.Flat) (P : Ideal A) :
    (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map).Flat := by
  let _ := θ.toAlgebra
  have : Module.Flat A B := hθ
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B P
  have h1 : (algebraMap (A ⧸ P) ((A ⧸ P) ⊗[A] B)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have h2 : Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map =
      (e.symm.toAlgHom.toRingHom).comp (algebraMap (A ⧸ P) ((A ⧸ P) ⊗[A] B)) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_toAlgHom, AlgEquiv.commutes]
    rfl
  rw [h2]
  exact RingHom.Flat.comp h1 (RingHom.Flat.of_bijective e.symm.bijective)

theorem logBaseChangeQuot_isLocalCompletion_id {R : Type*} [CommRing R] [IsLocalRing R]
    (hR : IsAdicComplete (maximalIdeal R) R) : LocalInvariant.IsLocalCompletion (RingHom.id R) :=
  ⟨hR, fun _ => Ideal.comap_id _, fun _ y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨a, rfl⟩⟩

theorem logBaseChangeQuot_derivation_transport {R R' : Type*} [CommRing R] [CommRing R']
    (χ : R ≃+* R') (d : Derivation ℤ R R) : ∃ d' : Derivation ℤ R' R', ∀ x, d' (χ x) = χ (d x) := by
  refine ⟨Derivation.mk' (χ.toAddEquiv.toAddMonoidHom.comp
    (d.toLinearMap.toAddMonoidHom.comp χ.symm.toAddEquiv.toAddMonoidHom)).toIntLinearMap
    (fun a b => ?_), fun x => ?_⟩
  · simp [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  · simp

theorem logBaseChangeQuot_fibre_isLocalCompletion {O₁ O₂ D₁ D₂ : Type*} [CommRing O₁] [CommRing O₂]
    [CommRing D₁] [CommRing D₂] [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁] [IsLocalRing D₂]
    [IsNoetherianRing D₁] [IsNoetherianRing D₂] (ρ : O₁ →+* O₂) {ι₁ : O₁ →+* D₁}
    (hι₁ : LocalInvariant.IsLocalCompletion ι₁) {ι₂ : O₂ →+* D₂}
    (hι₂ : LocalInvariant.IsLocalCompletion ι₂) {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    [IsLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ)] [IsLocalRing (D₂ ⧸ (maximalIdeal D₁).map θ)]
    (hle : (maximalIdeal O₁).map ρ ≤ ((maximalIdeal D₁).map θ).comap ι₂) :
    LocalInvariant.IsLocalCompletion (Ideal.quotientMap ((maximalIdeal D₁).map θ) ι₂ hle) := by
  classical
  set K := (maximalIdeal O₁).map ρ with hK
  set J := (maximalIdeal D₁).map θ with hJdef
  have hm₁ : (maximalIdeal O₁).map ι₁ = maximalIdeal D₁ :=
    LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hJK : J = K.map ι₂ := by
    rw [hJdef, ← hm₁, Ideal.map_map, hθ, ← Ideal.map_map]
  have hJtop : J ≠ ⊤ := fun h => by
    have : (1 : D₂ ⧸ J) = 0 := by
      rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem, h]; trivial
    exact one_ne_zero this
  have : IsAdicComplete (maximalIdeal D₂) D₂ := hι₂.isAdicComplete
  have hmT : (maximalIdeal D₂).map (Ideal.Quotient.mk J) = maximalIdeal (D₂ ⧸ J) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmS : (maximalIdeal O₂).map (Ideal.Quotient.mk K) = maximalIdeal (O₂ ⧸ K) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨?_, fun k => ?_, fun k y => ?_⟩
  · have h := sepFinite_quotient_isAdicComplete J hJtop
    exact h
  · ext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.mem_comap, Ideal.quotientMap_mk, ← hmT, ← hmS, ← Ideal.map_pow, ← Ideal.map_pow,
      Ideal.mem_quotient_iff_mem_sup, Ideal.mem_quotient_iff_mem_sup]
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
      rw [hJK] at hb
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hb
      choose κ hκ hgκ using fun l => (g l).2
      choose w hw using fun l => hι₂.surjective_mod_pow k (Ideal.Quotient.mk _ (f l))
      have hw' : ∀ l, ι₂ (w l) - f l ∈ maximalIdeal D₂ ^ k := fun l =>
        Ideal.Quotient.eq.1 (hw l)
      have h1 : ι₂ (x - ∑ l, w l * κ l) ∈ maximalIdeal D₂ ^ k := by
        have h2 : ι₂ (x - ∑ l, w l * κ l) = a - ∑ l, (ι₂ (w l) - f l) * ι₂ (κ l) := by
          rw [map_sub, ← hab, ← hfg, map_sum]
          simp only [map_mul, smul_eq_mul, hgκ]
          simp only [sub_mul, Finset.sum_sub_distrib]
          ring
        rw [h2]
        exact Ideal.sub_mem _ ha (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hw' l))
      have h3 : x - ∑ l, w l * κ l ∈ maximalIdeal O₂ ^ k := by
        rw [← hι₂.comap_pow k]; exact h1
      have h4 : x = (x - ∑ l, w l * κ l) + ∑ l, w l * κ l := by ring
      rw [h4]
      exact Submodule.add_mem_sup h3 (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hκ l))
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      refine Submodule.add_mem_sup ?_ ?_
      · have : a ∈ (maximalIdeal D₂ ^ k).comap ι₂ := by rw [hι₂.comap_pow]; exact ha
        exact this
      · rw [hJK]; exact Ideal.mem_map_of_mem _ hb
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hι₂.surjective_mod_pow k (Ideal.Quotient.mk _ y)
    refine ⟨Ideal.Quotient.mk K a, ?_⟩
    simp only [RingHom.comp_apply] at ha ⊢
    rw [Ideal.Quotient.eq, Ideal.quotientMap_mk, ← map_sub, ← hmT, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.1 ha)

theorem logBaseChangeQuot_prime_of_isPBasis {k ι : Type*} [Field k] {b : ι → k}
    (hb : IsPBasis (ringChar k) b) : (ringChar k).Prime := by
  classical
  rcases CharP.char_is_prime_or_zero k (ringChar k) with h | h
  · exact h
  · exfalso
    have hc : CharP k 0 := h ▸ ringChar.charP k
    have : CharZero k := CharP.charP_to_charZero k
    obtain ⟨a, ha, hax⟩ := hb.isPGenerating (2 : k)
    have hsupp : a.support ⊆ {0} := by
      intro μ hμ
      have hr := ha μ hμ
      rw [Finset.mem_singleton]
      ext i
      have := hr i
      rw [h] at this
      exact absurd this (Nat.not_lt_zero _)
    unfold PBasis.combination at hax
    rw [Finsupp.sum] at hax
    rcases Finset.subset_singleton_iff.1 hsupp with h0 | h0
    · rw [h0, Finset.sum_empty] at hax
      exact two_ne_zero hax.symm
    · rw [h0, Finset.sum_singleton, h, pow_zero, PBasis.monomial_zero, one_mul] at hax
      exact (by norm_num : (2 : k) ≠ 1) hax.symm

theorem logBaseChangeQuot_isLocalHom_mk {D : Type*} [CommRing D] [IsLocalRing D] (P : Ideal D)
    [IsLocalRing (D ⧸ P)] : IsLocalHom (Ideal.Quotient.mk P) := by
  have hmap : (maximalIdeal D).map (Ideal.Quotient.mk P) = maximalIdeal (D ⧸ P) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  exact ⟨fun a ha => by
    by_contra h
    exact (mem_maximalIdeal _).1 (hmap ▸ Ideal.mem_map_of_mem _ ((mem_maximalIdeal a).2 h)) ha⟩

theorem logBaseChangeQuot_residue_bijective {D : Type*} [CommRing D] [IsLocalRing D] (P : Ideal D)
    [IsLocalRing (D ⧸ P)] :
    haveI := logBaseChangeQuot_isLocalHom_mk P
    Function.Bijective (ResidueField.map (Ideal.Quotient.mk P)) := by
  have := logBaseChangeQuot_isLocalHom_mk P
  refine ⟨(ResidueField.map _).injective, fun c => ?_⟩
  obtain ⟨y, rfl⟩ := residue_surjective c
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨residue D x, by rw [ResidueField.map_residue]⟩

theorem logBaseChangeQuot_fibre {O₁ O₂ D₁ D₂ : Type*} [CommRing O₁] [CommRing O₂]
    [CommRing D₁] [CommRing D₂] [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁] [IsLocalRing D₂]
    [IsNoetherianRing D₁] [IsNoetherianRing D₂] (ρ : O₁ →+* O₂) [IsLocalHom ρ] {ι₁ : O₁ →+* D₁}
    (hι₁ : LocalInvariant.IsLocalCompletion ι₁) {ι₂ : O₂ →+* D₂}
    (hι₂ : LocalInvariant.IsLocalCompletion ι₂) {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁)
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0)
    (P : Ideal D₁) (hPm : P ≤ maximalIdeal D₁)
    [IsLocalRing (D₁ ⧸ P)] [IsLocalRing (D₂ ⧸ P.map θ)] :
    IsRegularLocalRing ((D₂ ⧸ P.map θ) ⧸
      (maximalIdeal (D₁ ⧸ P)).map (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map)) ∧
    ∃ d' : ιB → Derivation ℤ ((D₂ ⧸ P.map θ) ⧸
        (maximalIdeal (D₁ ⧸ P)).map (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map))
        ((D₂ ⧸ P.map θ) ⧸
        (maximalIdeal (D₁ ⧸ P)).map (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map)),
      ∀ i j, d' i (Ideal.Quotient.mk _ (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map
        (Ideal.Quotient.mk P (ι₁ (b j))))) = if j = i then 1 else 0 := by
  classical
  have := hS
  set J := (maximalIdeal D₁).map θ with hJdef
  set ρ' := Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map with hρ'
  have hθx : ∀ x, θ (ι₁ x) = ι₂ (ρ x) := fun x => RingHom.congr_fun hθ x
  have : IsLocalHom ι₁ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₁
  have : IsLocalHom ι₂ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₂
  have hm₁ : (maximalIdeal O₁).map ι₁ = maximalIdeal D₁ :=
    LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hle : ((maximalIdeal O₁).map ρ) ≤ J.comap ι₂ := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap, ← hθx]
    exact Ideal.mem_map_of_mem θ (map_nonunit ι₁ a ha)
  have hJm : J ≤ maximalIdeal D₂ := by
    rw [hJdef, ← hm₁, Ideal.map_map, hθ, Ideal.map_le_iff_le_comap]
    intro a ha
    exact map_nonunit (ι₂.comp ρ) a ha
  have hJtop : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D₂).ne_top hJm
  have : Nontrivial (D₂ ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJtop
  have : IsLocalRing (D₂ ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hψ : LocalInvariant.IsLocalCompletion (Ideal.quotientMap J ι₂ hle) :=
    logBaseChangeQuot_fibre_isLocalCompletion ρ hι₁ hι₂ hθ hle
  obtain ⟨χ, hχ⟩ := excGeneric_exists_equiv hψ
  have hreg : IsRegularLocalRing (AdicCompletion (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))) (O₂ ⧸ ((maximalIdeal O₁).map ρ))) :=
    (Excellent.completionFacts_isRegularLocalRing_iff (O₂ ⧸ ((maximalIdeal O₁).map ρ))).2 hS
  have hJ' : (maximalIdeal (D₁ ⧸ P)).map ρ' = J.map (Ideal.Quotient.mk (P.map θ)) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective,
      Ideal.map_map, hρ', Ideal.quotientMap_comp_mk, ← Ideal.map_map]
  have hsup : P.map θ ⊔ J = J := sup_eq_right.2 (Ideal.map_mono hPm)
  let E : ((D₂ ⧸ P.map θ) ⧸ (maximalIdeal (D₁ ⧸ P)).map ρ') ≃+* D₂ ⧸ J :=
    (Ideal.quotEquivOfEq hJ').trans ((DoubleQuot.quotQuotEquivQuotSup (P.map θ) J).trans
      (Ideal.quotEquivOfEq hsup))
  have hE : ∀ y : D₂, E (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ y)) = Ideal.Quotient.mk J y :=
    fun y => rfl
  let F := χ.trans E.symm
  have hF : ∀ x : O₂, F (algebraMap (O₂ ⧸ ((maximalIdeal O₁).map ρ)) (AdicCompletion (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))) (O₂ ⧸ ((maximalIdeal O₁).map ρ)))
      (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) x)) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (ι₂ x)) := by
    intro x
    simp only [F, RingEquiv.trans_apply, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, hχ]
    rw [RingEquiv.symm_apply_eq, hE]
    rfl
  refine ⟨IsRegularLocalRing.of_ringEquiv F, ?_⟩
  choose dh hdh using fun i =>
    derivationCompletion_exists_adicCompletion (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))) (d i)
  choose d' hd' using fun i => logBaseChangeQuot_derivation_transport F (dh i)
  refine ⟨d', fun i j => ?_⟩
  have h1 : Ideal.Quotient.mk ((maximalIdeal (D₁ ⧸ P)).map ρ') (ρ' (Ideal.Quotient.mk P (ι₁ (b j)))) =
      F (algebraMap (O₂ ⧸ ((maximalIdeal O₁).map ρ)) _ (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j)))) := by
    rw [hF, hρ', Ideal.quotientMap_mk, hθx]
  rw [h1]
  refine (hd' i _).trans ?_
  refine (congrArg F (hdh i _)).trans ?_
  refine (congrArg (fun z => F (algebraMap (O₂ ⧸ ((maximalIdeal O₁).map ρ)) (AdicCompletion (maximalIdeal (O₂ ⧸ ((maximalIdeal O₁).map ρ))) (O₂ ⧸ ((maximalIdeal O₁).map ρ))) z))
    (hd i j)).trans ?_
  split_ifs <;> simp

theorem logBaseChangeQuot_isPSeparable_transport {k₁ k₂ l₁ l₂ : Type*} [Field k₁] [Field k₂]
    [Field l₁] [Field l₂] {p : ℕ} [Fact p.Prime] (f : k₁ →+* k₂) (g : l₁ →+* l₂) (e₁ : k₁ ≃+* l₁) (e₂ : k₂ ≃+* l₂)
    (hcomm : g.comp (e₁ : k₁ →+* l₁) = (e₂ : k₂ →+* l₂).comp f) (hf : IsPSeparable p f) :
    IsPSeparable p g := by
  have h1 := hf.comp (LocalInvariant.baseChange_isPSeparable_ringEquiv (p := p) e₂)
  rw [← hcomm] at h1
  have h2 := (LocalInvariant.baseChange_isPSeparable_ringEquiv (p := p) e₁.symm).comp h1
  have h3 : (g.comp (e₁ : k₁ →+* l₁)).comp (e₁.symm : l₁ →+* k₁) = g := by
    ext c
    simp
  rwa [h3] at h2

theorem logBaseChangeQuot_residue_bijective_comp {O D : Type*} [CommRing O] [IsLocalRing O]
    [CommRing D] [IsLocalRing D] [IsNoetherianRing D] {ι : O →+* D}
    (hι : LocalInvariant.IsLocalCompletion ι) (P : Ideal D) [IsLocalRing (D ⧸ P)] :
    haveI := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι
    haveI := logBaseChangeQuot_isLocalHom_mk P
    Function.Bijective (ResidueField.map ((Ideal.Quotient.mk P).comp ι)) := by
  have := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι
  have := logBaseChangeQuot_isLocalHom_mk P
  refine ⟨(ResidueField.map _).injective, fun c => ?_⟩
  obtain ⟨y, rfl⟩ := residue_surjective c
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := LocalInvariant.baseChange_residue_surjective_of_isLocalCompletion hι
    (residue D x)
  refine ⟨residue O a, ?_⟩
  rw [ResidueField.map_residue, RingHom.comp_apply, ← ResidueField.map_residue (Ideal.Quotient.mk P),
    ha, ResidueField.map_residue]

theorem logBaseChangeQuot_isPBasis_quot {O₁ D₁ : Type*} [CommRing O₁] [IsLocalRing O₁]
    [CommRing D₁] [IsLocalRing D₁] [IsNoetherianRing D₁] {ι₁ : O₁ →+* D₁}
    (hι₁ : LocalInvariant.IsLocalCompletion ι₁) {ιB : Type*} {b : ιB → O₁}
    (hp : (ringChar (ResidueField O₁)).Prime)
    (hb : IsPBasis (ringChar (ResidueField O₁)) (fun i => residue O₁ (b i)))
    (P : Ideal D₁) [IsLocalRing (D₁ ⧸ P)] :
    IsPBasis (ringChar (ResidueField O₁))
      (fun i => residue (D₁ ⧸ P) (Ideal.Quotient.mk P (ι₁ (b i)))) := by
  have : Fact (ringChar (ResidueField O₁)).Prime := ⟨hp⟩
  have hb₁ := LocalInvariant.baseChange_isPBasis_residue_of_isLocalCompletion hι₁ hb
  have := logBaseChangeQuot_isLocalHom_mk P
  have := RegularPIndependent.isPBasis_map hp.ne_zero
    (RingEquiv.ofBijective _ (logBaseChangeQuot_residue_bijective P)) hb₁
  convert this using 2 with i
  exact (ResidueField.map_residue (Ideal.Quotient.mk P) (ι₁ (b i))).symm

theorem logBaseChangeQuot_isClassDD {D : Type*} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    (hc : IsAdicComplete (maximalIdeal D) D) (hinf : Infinite (ResidueField D)) {σ : Type*}
    [Fintype σ] {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (htf : IsTorsionFreeVia D φ) : IsClassDD D := by
  let ρ : MvPowerSeries (Fin (Fintype.card σ)) (ResidueField D) ≃ₐ[ResidueField D]
      MvPowerSeries σ (ResidueField D) :=
    MvPowerSeries.renameEquiv (ResidueField D) (Fintype.equivFin σ).symm
  have hρC : ∀ c, ρ.toRingEquiv (MvPowerSeries.C c) = MvPowerSeries.C c := fun c => by simp [ρ]
  refine ⟨inferInstance, hc, hinf, ⟨_, φ.comp ρ.toRingEquiv.toRingHom,
    LocalInvariant.admissibleFacts_isProjection_comp hφ ρ.toRingEquiv hρC, fun v d h => ?_⟩⟩
  rcases htf _ d h with h1 | h1
  · exact Or.inl ((map_eq_zero_iff ρ.toRingEquiv ρ.toRingEquiv.injective).1 h1)
  · exact Or.inr h1

theorem logBaseChangeQuot_torsionFree_of_tensor {O₁ D₁ D₂ V₁ V₂ : Type*} [CommRing O₁] [CommRing D₁]
    [IsLocalRing D₁] [CommRing D₂] [IsLocalRing D₂] [CommRing V₁] [CommRing V₂] [IsLocalRing V₂]
    [IsNoetherianRing V₂] [IsDomain V₁] [IsDomain V₂] [Algebra V₁ V₂] [Algebra V₁ D₁]
    [Algebra V₂ D₂] [Algebra V₁ D₂] [IsScalarTower V₁ V₂ D₂] [Module.Finite V₁ D₁]
    (hflat₀ : Module.Flat V₁ V₂)
    (ι₁ : O₁ →+* D₁) (I : Ideal O₁) (hI : I.map ι₁ = maximalIdeal D₁) (θ : D₁ →ₐ[V₁] D₂)
    (hflat : ((θ : D₁ →+* D₂).comp ι₁).Flat) (T : Ideal V₁)
    (hT1 : T.map (algebraMap V₁ D₁) ≤ maximalIdeal D₁)
    (hT2 : T.map (algebraMap V₁ V₂) ≤ maximalIdeal V₂) {N : ℕ}
    (hred : maximalIdeal D₁ ^ (N + 1) ≤ T.map (algebraMap V₁ D₁))
    (hres : ∀ d : D₁, ∃ v : V₁, d - algebraMap V₁ D₁ v ∈ maximalIdeal D₁)
    (hker : ∀ w : V₂, algebraMap V₂ D₂ w ∈ (maximalIdeal D₁).map θ →
      w ∈ T.map (algebraMap V₁ V₂))
    {r : ℕ} (e : Fin r → D₁)
    (hgen : ∀ y : D₂, ∃ c : Fin r → V₂, y = ∑ i, algebraMap V₂ D₂ (c i) * θ (e i))
    (htf : ∀ v d, algebraMap V₁ D₁ v * d = 0 → v = 0 ∨ d = 0) :
    ∀ v d, algebraMap V₂ D₂ v * d = 0 → v = 0 ∨ d = 0 := by
  classical
  set Ψ := Algebra.TensorProduct.lift (Algebra.ofId V₂ D₂) θ (fun _ _ => Commute.all _ _) with hΨdef
  have hΨ : ∀ v d, Ψ (v ⊗ₜ[V₁] d) = algebraMap V₂ D₂ v * θ d := fun v d => by
    rw [hΨdef, Algebra.TensorProduct.lift_tmul]
    rfl
  have hsurj : Function.Surjective Ψ := by
    intro y
    obtain ⟨c, rfl⟩ := hgen y
    exact ⟨∑ i, c i ⊗ₜ e i, by simp only [map_sum, hΨ]⟩
  have hinj := LocalInvariant.baseChangePatched_injective ι₁ I hI θ hflat T hT1 hT2 hred hres hker
    hsurj
  have hreg : ∀ c : nonZeroDivisors V₁, IsSMulRegular D₁ c := by
    intro c x y hxy
    have h1 : algebraMap V₁ D₁ (c : V₁) * (x - y) = 0 := by
      have h2 : (c : V₁) • x = (c : V₁) • y := hxy
      rw [Algebra.smul_def, Algebra.smul_def] at h2
      rw [mul_sub]
      exact sub_eq_zero.2 h2
    rcases htf _ _ h1 with h3 | h3
    · exact absurd h3 (nonZeroDivisors.coe_ne_zero c)
    · exact sub_eq_zero.1 h3
  have hf : Function.Injective (LocalizedModule.mkLinearMap (nonZeroDivisors V₁) D₁) :=
    (IsLocalizedModule.injective_iff_isRegular _ _).2 hreg
  have : Module.Flat V₁ (Localization (nonZeroDivisors V₁)) :=
    IsLocalization.flat _ (nonZeroDivisors V₁)
  have : Module.Flat V₁ (LocalizedModule (nonZeroDivisors V₁) D₁) :=
    Module.Flat.trans V₁ (Localization (nonZeroDivisors V₁)) (LocalizedModule (nonZeroDivisors V₁) D₁)
  have hg : Function.Injective
      ((LocalizedModule.mkLinearMap (nonZeroDivisors V₁) D₁).baseChange V₂) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hf
  have : Module.IsTorsionFree V₂ (V₂ ⊗[V₁] D₁) :=
    Function.Injective.moduleIsTorsionFree _ hg (fun r m => LinearMap.map_smul _ r m)
  intro v d hvd
  obtain ⟨t, rfl⟩ := hsurj d
  have h0 : Ψ (v • t) = Ψ 0 := by
    rw [map_zero, map_smul, Algebra.smul_def]
    exact hvd
  rcases smul_eq_zero.1 (hinj h0) with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [h, map_zero])

theorem logBaseChangeQuot_isTorsionFreeVia {O₁ D₁ D₂ : Type*} [CommRing O₁] [CommRing D₁]
    [IsLocalRing D₁] [CommRing D₂] [IsLocalRing D₂] [IsNoetherianRing D₂]
    (ι₁ : O₁ →+* D₁) (I : Ideal O₁) (hI : I.map ι₁ = maximalIdeal D₁) (θ : D₁ →+* D₂)
    (hflat : (θ.comp ι₁).Flat) {n : ℕ}
    {φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁}
    (hφ₁ : IsReductionProjection D₁ φ₁) (htf : IsTorsionFreeVia D₁ φ₁) {σ : Type*} [Fintype σ]
    (φ₂ : MvPowerSeries σ (ResidueField D₂) →+* D₂)
    (θ₀ : MvPowerSeries (Fin n) (ResidueField D₁) →+* MvPowerSeries σ (ResidueField D₂))
    (hθ₀flat : θ₀.Flat) (hcomp : φ₂.comp θ₀ = θ.comp φ₁)
    (hX : ∀ s, φ₂ (MvPowerSeries.X s) ∈ maximalIdeal D₂)
    (hθX : ∀ k, θ (φ₁ (MvPowerSeries.X k)) ∈ projectionIdeal D₂ φ₂)
    (hθ₀X : ∀ k, MvPowerSeries.constantCoeff (θ₀ (MvPowerSeries.X k)) = 0)
    (honto : ∀ y : D₂, ∃ v, y - φ₂ v ∈ (maximalIdeal D₁).map θ)
    (hker : ∀ v, φ₂ v ∈ (maximalIdeal D₁).map θ →
      v ∈ Ideal.span (Set.range fun k => θ₀ (MvPowerSeries.X k))) :
    IsTorsionFreeVia D₂ φ₂ := by
  classical
  obtain ⟨N, hN⟩ := hφ₁.exists_reduction
  obtain ⟨r, e, he⟩ : ∃ (r : ℕ) (e : Fin r → D₁), ∀ d : D₁,
      ∃ c : Fin r → MvPowerSeries (Fin n) (ResidueField D₁), d = ∑ i, φ₁ (c i) * e i := by
    let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D₁)) D₁ := φ₁.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D₁)) D₁ := hφ₁.isProjection.finite
    obtain ⟨r, e, hspan⟩ := Module.Finite.exists_fin (R := MvPowerSeries (Fin n) (ResidueField D₁))
      (M := D₁)
    refine ⟨r, e, fun d => ?_⟩
    have hd : d ∈ Submodule.span (MvPowerSeries (Fin n) (ResidueField D₁)) (Set.range e) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hd
    exact ⟨c, by rw [← hc]; rfl⟩
  have hgen := LocalInvariant.baseChangePatched_span θ hN φ₂ θ₀ hcomp hX hθX honto e he
  let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D₁)) (MvPowerSeries σ (ResidueField D₂)) :=
    θ₀.toAlgebra
  let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D₁)) D₁ := φ₁.toAlgebra
  let _ : Algebra (MvPowerSeries σ (ResidueField D₂)) D₂ := φ₂.toAlgebra
  let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D₁)) D₂ := (φ₂.comp θ₀).toAlgebra
  have : IsScalarTower (MvPowerSeries (Fin n) (ResidueField D₁))
      (MvPowerSeries σ (ResidueField D₂)) D₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D₁)) D₁ := hφ₁.isProjection.finite
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField D₁)) := NoZeroDivisors.to_isDomain _
  have : IsDomain (MvPowerSeries σ (ResidueField D₂)) := NoZeroDivisors.to_isDomain _
  have hloc₁ := hφ₁.isProjection.isLocalHom
  let θ' : D₁ →ₐ[MvPowerSeries (Fin n) (ResidueField D₁)] D₂ :=
    { θ with
      commutes' := fun v => by
        show θ (φ₁ v) = φ₂ (θ₀ v)
        rw [← RingHom.comp_apply θ φ₁, ← hcomp, RingHom.comp_apply] }
  have hXm : ∀ k, φ₁ (MvPowerSeries.X k) ∈ maximalIdeal D₁ := fun k => by
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := isUnit_of_map_unit φ₁ _ h
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at h'
    simp at h'
  have hT1 : (Ideal.span (Set.range MvPowerSeries.X)).map
      (algebraMap (MvPowerSeries (Fin n) (ResidueField D₁)) D₁) ≤ maximalIdeal D₁ := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact hXm k
  have hT2 : (Ideal.span (Set.range MvPowerSeries.X)).map
      (algebraMap (MvPowerSeries (Fin n) (ResidueField D₁)) (MvPowerSeries σ (ResidueField D₂))) ≤
        maximalIdeal (MvPowerSeries σ (ResidueField D₂)) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    show ¬ IsUnit (MvPowerSeries.constantCoeff (θ₀ (MvPowerSeries.X k)))
    rw [hθ₀X k]
    exact not_isUnit_zero
  have hred : maximalIdeal D₁ ^ (N + 1) ≤ (Ideal.span (Set.range MvPowerSeries.X)).map
      (algebraMap (MvPowerSeries (Fin n) (ResidueField D₁)) D₁) := by
    rw [hN, Ideal.map_span, ← Set.range_comp]
    exact Ideal.mul_le_left.trans (le_of_eq rfl)
  have hres : ∀ d : D₁, ∃ v : MvPowerSeries (Fin n) (ResidueField D₁),
      d - algebraMap _ D₁ v ∈ maximalIdeal D₁ := fun d =>
    ⟨MvPowerSeries.C (residue D₁ d), by
      rw [← residue_eq_zero_iff, map_sub]
      show residue D₁ d - residue D₁ (φ₁ (MvPowerSeries.C (residue D₁ d))) = 0
      rw [hφ₁.isProjection.residue_apply_C, sub_self]⟩
  have hker' : ∀ w : MvPowerSeries σ (ResidueField D₂),
      algebraMap _ D₂ w ∈ (maximalIdeal D₁).map θ' →
        w ∈ (Ideal.span (Set.range MvPowerSeries.X)).map
          (algebraMap (MvPowerSeries (Fin n) (ResidueField D₁)) (MvPowerSeries σ (ResidueField D₂))) := by
    intro w hw
    rw [Ideal.map_span, ← Set.range_comp]
    exact hker w hw
  exact logBaseChangeQuot_torsionFree_of_tensor (V₁ := MvPowerSeries (Fin n) (ResidueField D₁))
    (V₂ := MvPowerSeries σ (ResidueField D₂)) (RingHom.flat_algebraMap_iff.mp hθ₀flat) ι₁ I hI θ'
    hflat _ hT1 hT2 hred hres hker' e (fun y => hgen y) htf

theorem logBaseChangeQuot_sepData {D₁ D₂ : Type*} [CommRing D₁] [IsLocalRing D₁] [CommRing D₂]
    [IsLocalRing D₂] [IsNoetherianRing D₂] [IsAdicComplete (maximalIdeal D₂) D₂] {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField D₁) p] [CharP (ResidueField D₂) p] [CharP D₂ p]
    (θ : D₁ →+* D₂) [IsLocalHom θ] (hθm : (maximalIdeal D₁).map θ = maximalIdeal D₂)
    (hsepj : IsPSeparable p (ResidueField.map θ)) {n : ℕ}
    {φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁} (hφ₁ : IsReductionProjection D₁ φ₁) :
    ∃ φ₂ : MvPowerSeries (Fin n) (ResidueField D₂) →+* D₂,
      φ₂.comp (MvPowerSeries.map (ResidueField.map θ)) = θ.comp φ₁ ∧
      (∀ c, residue D₂ (φ₂ (MvPowerSeries.C c)) = c) ∧
      (∀ s, φ₂ (MvPowerSeries.X s) ∈ maximalIdeal D₂) ∧
      (∀ y : D₂, ∃ v, y - φ₂ v ∈ (maximalIdeal D₁).map θ) ∧
      (∀ v, φ₂ v ∈ (maximalIdeal D₁).map θ →
        v ∈ Ideal.span (Set.range fun k =>
          MvPowerSeries.map (ResidueField.map θ) (MvPowerSeries.X k : MvPowerSeries (Fin n) (ResidueField D₁)))) := by
  classical
  set j : ResidueField D₁ →+* ResidueField D₂ := ResidueField.map θ with hjdef
  have hφ₁loc := hφ₁.isProjection.isLocalHom
  have hi₁ : ∀ c, residue D₁ (φ₁ (MvPowerSeries.C c)) = c := hφ₁.isProjection.residue_apply_C
  obtain ⟨B, hB⟩ := exists_isPBasis (p := p) (ResidueField D₁)
  have hjB : IsPIndependent p (fun x : B => j x) := hsepj B hB.isPIndependent
  have hjB' : IsPIndependent p (Subtype.val : (j '' B) → ResidueField D₂) :=
    IsPIndependent.comp_equiv (Equiv.Set.image j B j.injective) hjB
  obtain ⟨S, hBS, hS'⟩ := PBasis.exists_isPBasis_superset hjB'
  let lift : S → D₂ := fun y => if h : ∃ b ∈ B, j b = y.1 then θ (φ₁ (MvPowerSeries.C h.choose))
    else (residue_surjective y.1).choose
  have hlift : ∀ y, residue D₂ (lift y) = y := by
    intro y
    by_cases h : ∃ b ∈ B, j b = y.1
    · simp only [lift, dif_pos h]
      rw [← ResidueField.map_residue θ, hi₁, h.choose_spec.2]
    · simp only [lift, dif_neg h]
      exact (residue_surjective y.1).choose_spec
  obtain ⟨i₂, ⟨hi₂, hi₂S⟩, -⟩ := coefficientField_existsUnique (p := p) hS' lift hlift
  have hi₂j : i₂.comp j = θ.comp (φ₁.comp MvPowerSeries.C) := by
    apply eq_of_residue_comp_eq (p := p) hB
    · ext c
      simp only [RingHom.comp_apply, hi₂]
      rw [← ResidueField.map_residue θ, hi₁]
    · intro b
      have hmem : j b ∈ S := hBS ⟨b, b.2, rfl⟩
      have h := hi₂S ⟨j b, hmem⟩
      have hex : ∃ b' ∈ B, j b' = j b := ⟨b, b.2, rfl⟩
      simp only [lift, dif_pos hex] at h
      simp only [RingHom.comp_apply]
      rw [h]
      have : hex.choose = b := j.injective hex.choose_spec.2
      rw [this]
  have hy : ∀ k, θ (φ₁ (MvPowerSeries.X k)) ∈ maximalIdeal D₂ := fun k => by
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := isUnit_of_map_unit φ₁ (MvPowerSeries.X k) (isUnit_of_map_unit θ (φ₁ (MvPowerSeries.X k)) h)
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at h'
    simp at h'
  obtain ⟨φ₂, ⟨hφ₂C, hφ₂X, hφ₂pow⟩, -⟩ := substitution_existsUnique i₂ (maximalIdeal D₂)
    (fun k => θ (φ₁ (MvPowerSeries.X k))) hy
  have hφ₂Cc : ∀ c, φ₂ (MvPowerSeries.C c) = i₂ c := fun c => by rw [← hφ₂C, RingHom.comp_apply]
  have hmapm : (seriesMaximalIdeal (Fin n) (ResidueField D₁)).map (MvPowerSeries.map j) ≤
      seriesMaximalIdeal (Fin n) (ResidueField D₂) := by
    rw [Ideal.map_le_iff_le_comap]
    intro v hv
    rw [Ideal.mem_comap, mem_seriesMaximalIdeal, MvPowerSeries.constantCoeff_map,
      mem_seriesMaximalIdeal.1 hv, map_zero]
  have hφ₁m : (seriesMaximalIdeal (Fin n) (ResidueField D₁)).map φ₁ ≤ maximalIdeal D₁ := by
    rw [Ideal.map_le_iff_le_comap]
    intro v hv
    rw [Ideal.mem_comap]
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := isUnit_of_map_unit φ₁ _ h
    rw [MvPowerSeries.isUnit_iff_constantCoeff, mem_seriesMaximalIdeal.1 hv] at h'
    exact not_isUnit_zero h'
  have hcomp : φ₂.comp (MvPowerSeries.map j) = θ.comp φ₁ := by
    obtain ⟨Φ, -, huniq⟩ := substitution_existsUnique (θ.comp (φ₁.comp MvPowerSeries.C))
      (maximalIdeal D₂) (fun k => θ (φ₁ (MvPowerSeries.X k))) hy
    have h1 := huniq (φ₂.comp (MvPowerSeries.map j)) ⟨by
        ext c
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPowerSeries.map_C, hφ₂Cc, ← hi₂j,
          RingHom.comp_apply],
      fun k => by rw [RingHom.comp_apply, MvPowerSeries.map_X, hφ₂X],
      fun N => by
        rw [← Ideal.map_map]
        refine (Ideal.map_mono ?_).trans (hφ₂pow N)
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono hmapm N⟩
    have h2 := huniq (θ.comp φ₁) ⟨by rw [RingHom.comp_assoc], fun k => rfl, fun N => by
        rw [← Ideal.map_map]
        calc _ ≤ ((maximalIdeal D₁) ^ N).map θ := Ideal.map_mono (by
              rw [Ideal.map_pow]
              exact Ideal.pow_right_mono hφ₁m N)
          _ = maximalIdeal D₂ ^ N := by rw [Ideal.map_pow, hθm]⟩
    rw [h1, h2]
  have hinjmap : Function.Injective (MvPowerSeries.map (σ := Fin n) j) := by
    intro f g h
    ext μ
    have := congrArg (MvPowerSeries.coeff μ) h
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this
    exact j.injective this
  have hC : ∀ c, residue D₂ (φ₂ (MvPowerSeries.C c)) = c := fun c => by rw [hφ₂Cc, hi₂]
  have hX : ∀ k, φ₂ (MvPowerSeries.X k) ∈ maximalIdeal D₂ := fun k => by rw [hφ₂X]; exact hy k
  refine ⟨φ₂, hcomp, hC, hX, fun y => ⟨MvPowerSeries.C (residue D₂ y), by
      rw [hθm, ← residue_eq_zero_iff, map_sub, hC, sub_self]⟩, fun v hv => ?_⟩
  rw [hθm, ← residue_eq_zero_iff, LocalInvariant.baseChangeCore_residue φ₂ hC hX] at hv
  have h1 : v ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) (ResidueField D₂))) :=
    MonicSystem.riTay_seriesMaximalIdeal_le_span (mem_seriesMaximalIdeal.2 hv)
  convert h1 using 3
  funext k
  exact MvPowerSeries.map_X j k

section BaseChangeQuot

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [CommRing O₂] [CommRing D₁] [CommRing D₂]
  [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁] [IsLocalRing D₂]

theorem logBaseChangeQuot_fs_of [IsNoetherianRing D₁] [IsNoetherianRing D₂] (ρ : O₁ →+* O₂) [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁)
    (hb : IsPBasis (ringChar (ResidueField O₁)) (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0)
    (P : Ideal D₁) (hPm : P ≤ maximalIdeal D₁)
    (hpP : ((ringChar (ResidueField O₁) : ℕ) : D₁) ∈ P)
    [IsLocalRing (D₁ ⧸ P)] [IsLocalRing (D₂ ⧸ P.map θ)] (hQ₁ : IsClassDD (D₁ ⧸ P)) {n : ℕ}
    (φ₁ : MvPowerSeries (Fin n) (ResidueField (D₁ ⧸ P)) →+* D₁ ⧸ P)
    (hφ₁ : IsReductionProjection (D₁ ⧸ P) φ₁)
    (hφ₁b : ∀ i, φ₁ (MvPowerSeries.C (residue (D₁ ⧸ P) (Ideal.Quotient.mk P (ι₁ (b i))))) =
      Ideal.Quotient.mk P (ι₁ (b i))) :
    IsClassDD (D₂ ⧸ P.map θ) ∧
    ∃ (s : Set ιB) (e : ℕ)
      (φ₂ : MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) (ResidueField (D₂ ⧸ P.map θ)) →+* D₂ ⧸ P.map θ)
      (θ₀ : MvPowerSeries (Fin n) (ResidueField (D₁ ⧸ P)) →+*
        MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) (ResidueField (D₂ ⧸ P.map θ)))
      (j : ResidueField (D₁ ⧸ P) →+* ResidueField (D₂ ⧸ P.map θ)),
      IsReductionProjection (D₂ ⧸ P.map θ) φ₂ ∧ s.Finite ∧
      IsTayMap (ringChar (ResidueField O₁)) j
        (fun i => residue (D₁ ⧸ P) (Ideal.Quotient.mk P (ι₁ (b i)))) s θ₀ ∧
      φ₂.comp θ₀ = (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map).comp φ₁ ∧
      (∀ (m : ℕ) (x : Fin m → D₁ ⧸ P)
        (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField (D₁ ⧸ P))) (Fin m)),
        Function.Surjective (MvPolynomial.eval₂Hom φ₁ x) → IsCharacteristicSystem (D₁ ⧸ P) φ₁ x f →
          Function.Surjective (MvPolynomial.eval₂Hom φ₂ ((Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) ∘ x)) ∧
            IsCharacteristicSystem (D₂ ⧸ P.map θ) φ₂ ((Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) ∘ x) (f.map θ₀)) ∧
      (Function.Surjective φ₁ → Function.Surjective φ₂) := by
  classical
  have hp : (ringChar (ResidueField O₁)).Prime := logBaseChangeQuot_prime_of_isPBasis hb
  have : Fact (ringChar (ResidueField O₁)).Prime := ⟨hp⟩
  have : IsLocalHom ι₁ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₁
  have : IsLocalHom ι₂ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₂
  have hm₁ : (maximalIdeal O₁).map ι₁ = maximalIdeal D₁ :=
    LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hθm : (maximalIdeal D₁).map θ ≤ maximalIdeal D₂ := by
    rw [← hm₁, Ideal.map_map, hθ, Ideal.map_le_iff_le_comap]
    intro a ha
    exact map_nonunit (ι₂.comp ρ) a ha
  have : IsAdicComplete (maximalIdeal D₂) D₂ := hι₂.isAdicComplete
  have hPtop : P.map θ ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal D₂).ne_top ((Ideal.map_mono hPm).trans hθm)
  have hQ₂c : IsAdicComplete (maximalIdeal (D₂ ⧸ P.map θ)) (D₂ ⧸ P.map θ) :=
    sepFinite_quotient_isAdicComplete _ hPtop
  have hmQ₁ : (maximalIdeal D₁).map (Ideal.Quotient.mk P) = maximalIdeal (D₁ ⧸ P) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmQ₂ : (maximalIdeal D₂).map (Ideal.Quotient.mk (P.map θ)) = maximalIdeal (D₂ ⧸ P.map θ) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hρ'm : (maximalIdeal (D₁ ⧸ P)).map (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) ≤
      maximalIdeal (D₂ ⧸ P.map θ) := by
    rw [← hmQ₁, Ideal.map_map, Ideal.quotientMap_comp_mk, ← Ideal.map_map, ← hmQ₂]
    exact Ideal.map_mono hθm
  have : IsLocalHom (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) :=
    ((local_hom_TFAE _).out 3 1).mp hρ'm
  have hp1 : ((ringChar (ResidueField O₁) : ℕ) : D₁ ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  have hp2 : ((ringChar (ResidueField O₁) : ℕ) : D₂ ⧸ P.map θ) = 0 := by
    rw [← map_natCast (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map), hp1, map_zero]
  have : CharP (ResidueField (D₁ ⧸ P)) (ringChar (ResidueField O₁)) :=
    PBasisRegular.charP_of_cast_eq_zero (by rw [← map_natCast (residue (D₁ ⧸ P)), hp1, map_zero])
  have : CharP (ResidueField (D₂ ⧸ P.map θ)) (ringChar (ResidueField O₁)) :=
    PBasisRegular.charP_of_cast_eq_zero
      (by rw [← map_natCast (residue (D₂ ⧸ P.map θ)), hp2, map_zero])
  have : CharP (D₂ ⧸ P.map θ) (ringChar (ResidueField O₁)) :=
    PBasisRegular.charP_of_cast_eq_zero hp2
  have hι₁' := logBaseChangeQuot_isLocalCompletion_id hQ₁.isAdicComplete
  have hι₂' := logBaseChangeQuot_isLocalCompletion_id hQ₂c
  have hθflat : θ.Flat := logBaseChangeSteps_flat ρ hι₁ hι₂ hflat hθ
  have hρ'flat : (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map).Flat :=
    logBaseChangeQuot_quotientMap_flat θ hθflat P
  have hflat' : ((RingHom.id (D₂ ⧸ P.map θ)).comp
      (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map)).Flat := by
    rw [RingHom.id_comp]; exact hρ'flat
  have hθ' : (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map).comp (RingHom.id (D₁ ⧸ P)) =
      (RingHom.id (D₂ ⧸ P.map θ)).comp (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) := by
    rw [RingHom.comp_id, RingHom.id_comp]
  have hb₁ := LocalInvariant.baseChange_isPBasis_residue_of_isLocalCompletion hι₁ hb
  have := logBaseChangeQuot_isLocalHom_mk P
  have hb' : IsPBasis (ringChar (ResidueField O₁))
      (fun i => residue (D₁ ⧸ P) (Ideal.Quotient.mk P (ι₁ (b i)))) := by
    have := RegularPIndependent.isPBasis_map hp.ne_zero
      (RingEquiv.ofBijective _ (logBaseChangeQuot_residue_bijective P)) hb₁
    convert this using 2 with i
    exact (ResidueField.map_residue (Ideal.Quotient.mk P) (ι₁ (b i))).symm
  obtain ⟨hS', d', hd'⟩ := logBaseChangeQuot_fibre ρ hι₁ hι₂ hθ hS b d hd P hPm
  obtain ⟨s, e, φ₂, θ₀, j, hs, hTay, hθ₀inj, hcomp, hC, hX, honto, hker, hmax⟩ :=
    LocalInvariant.baseChangePatched_exists_tayData (p := ringChar (ResidueField O₁)) hQ₁
      (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) hι₁' hι₂' hflat' hθ' hS'
      (fun i => Ideal.Quotient.mk P (ι₁ (b i))) hb' d' hd' hφ₁ hφ₁b
  have : Fintype s := hs.fintype
  obtain ⟨hφ₂, htr⟩ := LocalInvariant.baseChangeCore (RingHom.id (D₁ ⧸ P))
    (maximalIdeal (D₁ ⧸ P)) (Ideal.map_id _) (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map)
    hflat' hρ'm hφ₁ φ₂ θ₀ hθ₀inj hcomp hC hX honto hker hmax
  obtain ⟨N, hN⟩ := hφ₁.exists_reduction
  have hθX : ∀ k, Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map (φ₁ (MvPowerSeries.X k)) ∈
      projectionIdeal (D₂ ⧸ P.map θ) φ₂ := fun k => by
    rw [← RingHom.comp_apply _ φ₁, ← hcomp, RingHom.comp_apply, hTay.apply_X]
    exact Ideal.subset_span ⟨Sum.inl k, rfl⟩
  have hDD : IsClassDD (D₂ ⧸ P.map θ) := by
    have htf₁ : IsTorsionFreeVia (D₁ ⧸ P) φ₁ :=
      LocalInvariant.admissibleFacts_isTorsionFreeVia hQ₁ hφ₁.isProjection
    have hθ₀flat : θ₀.Flat := logTayMap_flat hTay
    have hθ₀X : ∀ k, MvPowerSeries.constantCoeff (θ₀ (MvPowerSeries.X k)) = 0 := fun k => by
      rw [hTay.apply_X, MvPowerSeries.constantCoeff_X]
    have htf₂ := logBaseChangeQuot_isTorsionFreeVia (RingHom.id (D₁ ⧸ P)) (maximalIdeal (D₁ ⧸ P))
      (Ideal.map_id _) (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) hflat' hφ₁ htf₁ φ₂ θ₀
      hθ₀flat hcomp hX hθX hθ₀X honto hker
    exact logBaseChangeQuot_isClassDD hQ₂c
      (@Infinite.of_injective _ _ hQ₁.infinite_residueField j j.injective) hφ₂.isProjection htf₂
  refine ⟨hDD, s, e, φ₂, θ₀, j, hφ₂, hs, hTay, hcomp, htr, fun hsurj => ?_⟩
  have hgen := LocalInvariant.baseChangePatched_span
    (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) hN φ₂ θ₀ hcomp hX hθX honto
    (fun _ : Fin 1 => (1 : D₁ ⧸ P)) (fun x => by
      obtain ⟨c, rfl⟩ := hsurj x
      exact ⟨fun _ => c, by simp⟩)
  intro y
  obtain ⟨c, hc⟩ := hgen y
  exact ⟨c 0, by rw [hc]; simp⟩

theorem logBaseChangeQuot_sep_of [IsNoetherianRing D₁] [IsNoetherianRing D₂] (ρ : O₁ →+* O₂) [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂)
    (hj : IsPSeparable (ringChar (ResidueField O₁)) (ResidueField.map ρ))
    (hp : (ringChar (ResidueField O₁)).Prime)
    (P : Ideal D₁) (hPm : P ≤ maximalIdeal D₁)
    (hpP : ((ringChar (ResidueField O₁) : ℕ) : D₁) ∈ P)
    [IsLocalRing (D₁ ⧸ P)] [IsLocalRing (D₂ ⧸ P.map θ)] (hQ₁ : IsClassDD (D₁ ⧸ P)) {n : ℕ}
    (φ₁ : MvPowerSeries (Fin n) (ResidueField (D₁ ⧸ P)) →+* D₁ ⧸ P)
    (hφ₁ : IsReductionProjection (D₁ ⧸ P) φ₁) :
    IsClassDD (D₂ ⧸ P.map θ) ∧
    ∃ (φ₂ : MvPowerSeries (Fin n) (ResidueField (D₂ ⧸ P.map θ)) →+* D₂ ⧸ P.map θ)
      (j : ResidueField (D₁ ⧸ P) →+* ResidueField (D₂ ⧸ P.map θ)),
      IsReductionProjection (D₂ ⧸ P.map θ) φ₂ ∧
      IsPSeparable (ringChar (ResidueField O₁)) j ∧
      φ₂.comp (MvPowerSeries.map j) = (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map).comp φ₁ ∧
      (∀ (m : ℕ) (x : Fin m → D₁ ⧸ P)
        (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField (D₁ ⧸ P))) (Fin m)),
        Function.Surjective (MvPolynomial.eval₂Hom φ₁ x) → IsCharacteristicSystem (D₁ ⧸ P) φ₁ x f →
          Function.Surjective (MvPolynomial.eval₂Hom φ₂ ((Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) ∘ x)) ∧
            IsCharacteristicSystem (D₂ ⧸ P.map θ) φ₂ ((Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) ∘ x)
              (f.map (MvPowerSeries.map j))) ∧
      (Function.Surjective φ₁ → Function.Surjective φ₂) := by
  classical
  have : Fact (ringChar (ResidueField O₁)).Prime := ⟨hp⟩
  have : IsLocalHom ι₁ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₁
  have : IsLocalHom ι₂ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₂
  have hm₁ : (maximalIdeal O₁).map ι₁ = maximalIdeal D₁ :=
    LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hm₂ : (maximalIdeal O₂).map ι₂ = maximalIdeal D₂ :=
    LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₂
  have hθx : ∀ x, θ (ι₁ x) = ι₂ (ρ x) := fun x => RingHom.congr_fun hθ x
  have hθm : (maximalIdeal D₁).map θ = maximalIdeal D₂ := by
    rw [← hm₁, Ideal.map_map, hθ, ← Ideal.map_map, hS, hm₂]
  have : IsAdicComplete (maximalIdeal D₂) D₂ := hι₂.isAdicComplete
  have hPtop : P.map θ ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal D₂).ne_top ((Ideal.map_mono hPm).trans hθm.le)
  have hQ₂c : IsAdicComplete (maximalIdeal (D₂ ⧸ P.map θ)) (D₂ ⧸ P.map θ) :=
    sepFinite_quotient_isAdicComplete _ hPtop
  have hmQ₁ : (maximalIdeal D₁).map (Ideal.Quotient.mk P) = maximalIdeal (D₁ ⧸ P) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmQ₂ : (maximalIdeal D₂).map (Ideal.Quotient.mk (P.map θ)) = maximalIdeal (D₂ ⧸ P.map θ) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hρ'm : (maximalIdeal (D₁ ⧸ P)).map (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) =
      maximalIdeal (D₂ ⧸ P.map θ) := by
    rw [← hmQ₁, Ideal.map_map, Ideal.quotientMap_comp_mk, ← Ideal.map_map, hθm, hmQ₂]
  have : IsLocalHom (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) :=
    ((local_hom_TFAE _).out 3 1).mp hρ'm.le
  have hp1 : ((ringChar (ResidueField O₁) : ℕ) : D₁ ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  have hp2 : ((ringChar (ResidueField O₁) : ℕ) : D₂ ⧸ P.map θ) = 0 := by
    rw [← map_natCast (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map), hp1, map_zero]
  have : CharP (ResidueField (D₁ ⧸ P)) (ringChar (ResidueField O₁)) :=
    PBasisRegular.charP_of_cast_eq_zero (by rw [← map_natCast (residue (D₁ ⧸ P)), hp1, map_zero])
  have : CharP (ResidueField (D₂ ⧸ P.map θ)) (ringChar (ResidueField O₁)) :=
    PBasisRegular.charP_of_cast_eq_zero
      (by rw [← map_natCast (residue (D₂ ⧸ P.map θ)), hp2, map_zero])
  have : CharP (D₂ ⧸ P.map θ) (ringChar (ResidueField O₁)) :=
    PBasisRegular.charP_of_cast_eq_zero hp2
  have hθflat : θ.Flat := logBaseChangeSteps_flat ρ hι₁ hι₂ hflat hθ
  have hρ'flat : (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map).Flat :=
    logBaseChangeQuot_quotientMap_flat θ hθflat P
  have hflat' : ((Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map).comp
      (RingHom.id (D₁ ⧸ P))).Flat := by
    rw [RingHom.comp_id]; exact hρ'flat
  have := logBaseChangeQuot_isLocalHom_mk P
  have := logBaseChangeQuot_isLocalHom_mk (P.map θ)
  have hsep : IsPSeparable (ringChar (ResidueField O₁))
      (ResidueField.map (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map)) := by
    refine logBaseChangeQuot_isPSeparable_transport (ResidueField.map ρ) _
      (RingEquiv.ofBijective _ (logBaseChangeQuot_residue_bijective_comp hι₁ P))
      (RingEquiv.ofBijective _ (logBaseChangeQuot_residue_bijective_comp hι₂ (P.map θ))) ?_ hj
    ext c
    obtain ⟨a, rfl⟩ := residue_surjective c
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.ofBijective_apply,
      ResidueField.map_residue, Ideal.quotientMap_mk, hθx]
  obtain ⟨φ₂, hcomp, hC, hX, honto, hker⟩ :=
    logBaseChangeQuot_sepData (p := ringChar (ResidueField O₁))
      (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) hρ'm hsep hφ₁
  have hinjmap : Function.Injective (MvPowerSeries.map (σ := Fin n)
      (ResidueField.map (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map))) := by
    intro f g h
    ext μ
    have := congrArg (MvPowerSeries.coeff μ) h
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this
    exact (ResidueField.map _).injective this
  obtain ⟨hφ₂, htr⟩ := LocalInvariant.baseChangeCore (RingHom.id (D₁ ⧸ P))
    (maximalIdeal (D₁ ⧸ P)) (Ideal.map_id _) (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map)
    hflat' hρ'm.le hφ₁ φ₂ _ hinjmap hcomp hC hX honto hker (by rw [hρ'm]; exact le_sup_left)
  obtain ⟨N, hN⟩ := hφ₁.exists_reduction
  have hθX : ∀ k, Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map (φ₁ (MvPowerSeries.X k)) ∈
      projectionIdeal (D₂ ⧸ P.map θ) φ₂ := fun k => by
    rw [← RingHom.comp_apply _ φ₁, ← hcomp, RingHom.comp_apply, MvPowerSeries.map_X]
    exact Ideal.subset_span ⟨k, rfl⟩
  have hDD : IsClassDD (D₂ ⧸ P.map θ) := by
    have htf₁ : IsTorsionFreeVia (D₁ ⧸ P) φ₁ :=
      LocalInvariant.admissibleFacts_isTorsionFreeVia hQ₁ hφ₁.isProjection
    have hθ₀X : ∀ k, MvPowerSeries.constantCoeff (MvPowerSeries.map
        (ResidueField.map (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map))
        (MvPowerSeries.X k : MvPowerSeries (Fin n) (ResidueField (D₁ ⧸ P)))) = 0 := fun k => by
      rw [MvPowerSeries.map_X, MvPowerSeries.constantCoeff_X]
    have htf₂ := logBaseChangeQuot_isTorsionFreeVia (RingHom.id (D₁ ⧸ P)) (maximalIdeal (D₁ ⧸ P))
      (Ideal.map_id _) (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) hflat' hφ₁ htf₁ φ₂ _
      (logMvPowerSeries_map_flat _) hcomp hX hθX hθ₀X honto hker
    exact logBaseChangeQuot_isClassDD hQ₂c
      (@Infinite.of_injective _ _ hQ₁.infinite_residueField _
        (ResidueField.map (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map)).injective)
      hφ₂.isProjection htf₂
  refine ⟨hDD, φ₂, ResidueField.map (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map), hφ₂, hsep,
    hcomp, htr, fun hsurj => ?_⟩
  have hgen := LocalInvariant.baseChangePatched_span
    (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) hN φ₂ _ hcomp hX hθX honto
    (fun _ : Fin 1 => (1 : D₁ ⧸ P)) (fun x => by
      obtain ⟨c, rfl⟩ := hsurj x
      exact ⟨fun _ => c, by simp⟩)
  intro y
  obtain ⟨c, hc⟩ := hgen y
  exact ⟨c 0, by rw [hc]; simp⟩

theorem logBaseChangeQuot_fs [IsNoetherianRing D₁] [IsNoetherianRing D₂] (ρ : O₁ →+* O₂) [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁)
    (hb : IsPBasis (ringChar (ResidueField O₁)) (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0)
    (P : Ideal D₁) (hPm : P ≤ maximalIdeal D₁)
    (hpP : ((ringChar (ResidueField O₁) : ℕ) : D₁) ∈ P)
    [IsLocalRing (D₁ ⧸ P)] [IsLocalRing (D₂ ⧸ P.map θ)] (hQ₁ : IsClassDD (D₁ ⧸ P)) :
    IsClassDD (D₂ ⧸ P.map θ) ∧
    ∃ (n : ℕ) (φ₁ : MvPowerSeries (Fin n) (ResidueField (D₁ ⧸ P)) →+* D₁ ⧸ P) (s : Set ιB) (e : ℕ)
      (φ₂ : MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) (ResidueField (D₂ ⧸ P.map θ)) →+* D₂ ⧸ P.map θ)
      (θ₀ : MvPowerSeries (Fin n) (ResidueField (D₁ ⧸ P)) →+*
        MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) (ResidueField (D₂ ⧸ P.map θ)))
      (j : ResidueField (D₁ ⧸ P) →+* ResidueField (D₂ ⧸ P.map θ)),
      IsReductionProjection (D₁ ⧸ P) φ₁ ∧ IsReductionProjection (D₂ ⧸ P.map θ) φ₂ ∧ s.Finite ∧
      IsTayMap (ringChar (ResidueField O₁)) j
        (fun i => residue (D₁ ⧸ P) (Ideal.Quotient.mk P (ι₁ (b i)))) s θ₀ ∧
      φ₂.comp θ₀ = (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map).comp φ₁ ∧
      ∀ (m : ℕ) (x : Fin m → D₁ ⧸ P)
        (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField (D₁ ⧸ P))) (Fin m)),
        Function.Surjective (MvPolynomial.eval₂Hom φ₁ x) → IsCharacteristicSystem (D₁ ⧸ P) φ₁ x f →
          Function.Surjective (MvPolynomial.eval₂Hom φ₂ ((Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) ∘ x)) ∧
            IsCharacteristicSystem (D₂ ⧸ P.map θ) φ₂ ((Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) ∘ x) (f.map θ₀) := by
  classical
  have hp : (ringChar (ResidueField O₁)).Prime := logBaseChangeQuot_prime_of_isPBasis hb
  have : Fact (ringChar (ResidueField O₁)).Prime := ⟨hp⟩
  have hp1 : ((ringChar (ResidueField O₁) : ℕ) : D₁ ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  have : CharP (D₁ ⧸ P) (ringChar (ResidueField O₁)) := PBasisRegular.charP_of_cast_eq_zero hp1
  have : CharP (ResidueField (D₁ ⧸ P)) (ringChar (ResidueField O₁)) :=
    PBasisRegular.charP_of_cast_eq_zero (by rw [← map_natCast (residue (D₁ ⧸ P)), hp1, map_zero])
  have : IsAdicComplete (maximalIdeal (D₁ ⧸ P)) (D₁ ⧸ P) := hQ₁.isAdicComplete
  obtain ⟨n, φ, hφ, -⟩ := ClassDD.exists_isReductionProjection hQ₁
  have hb' := logBaseChangeQuot_isPBasis_quot hι₁ hp hb P
  obtain ⟨i₁, ⟨hi₁, hi₁b⟩, -⟩ := coefficientField_existsUnique (p := ringChar (ResidueField O₁)) hb'
    (fun i => Ideal.Quotient.mk P (ι₁ (b i))) (fun i => rfl)
  obtain ⟨φ₁, hφ₁, hφ₁C, -⟩ := LocalInvariant.baseChange_exists_reductionProjection_comp_C hQ₁ hφ i₁ hi₁
  have hφ₁b : ∀ i, φ₁ (MvPowerSeries.C (residue (D₁ ⧸ P) (Ideal.Quotient.mk P (ι₁ (b i))))) =
      Ideal.Quotient.mk P (ι₁ (b i)) := fun i => by
    rw [← RingHom.comp_apply, hφ₁C, hi₁b]
  obtain ⟨hDD, s, e, φ₂, θ₀, j, hφ₂, hs, hTay, hcomp, htr, -⟩ :=
    logBaseChangeQuot_fs_of ρ hι₁ hι₂ hflat hθ hS b hb d hd P hPm hpP hQ₁ φ₁ hφ₁ hφ₁b
  exact ⟨hDD, n, φ₁, s, e, φ₂, θ₀, j, hφ₁, hφ₂, hs, hTay, hcomp, htr⟩

theorem logBaseChangeQuot_sep [IsNoetherianRing D₁] [IsNoetherianRing D₂] (ρ : O₁ →+* O₂) [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂)
    (hj : IsPSeparable (ringChar (ResidueField O₁)) (ResidueField.map ρ))
    (hp : (ringChar (ResidueField O₁)).Prime)
    (P : Ideal D₁) (hPm : P ≤ maximalIdeal D₁)
    (hpP : ((ringChar (ResidueField O₁) : ℕ) : D₁) ∈ P)
    [IsLocalRing (D₁ ⧸ P)] [IsLocalRing (D₂ ⧸ P.map θ)] (hQ₁ : IsClassDD (D₁ ⧸ P)) :
    IsClassDD (D₂ ⧸ P.map θ) ∧
    ∃ (n : ℕ) (φ₁ : MvPowerSeries (Fin n) (ResidueField (D₁ ⧸ P)) →+* D₁ ⧸ P)
      (φ₂ : MvPowerSeries (Fin n) (ResidueField (D₂ ⧸ P.map θ)) →+* D₂ ⧸ P.map θ)
      (j : ResidueField (D₁ ⧸ P) →+* ResidueField (D₂ ⧸ P.map θ)),
      IsReductionProjection (D₁ ⧸ P) φ₁ ∧ IsReductionProjection (D₂ ⧸ P.map θ) φ₂ ∧
      IsPSeparable (ringChar (ResidueField O₁)) j ∧
      φ₂.comp (MvPowerSeries.map j) = (Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map).comp φ₁ ∧
      ∀ (m : ℕ) (x : Fin m → D₁ ⧸ P)
        (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField (D₁ ⧸ P))) (Fin m)),
        Function.Surjective (MvPolynomial.eval₂Hom φ₁ x) → IsCharacteristicSystem (D₁ ⧸ P) φ₁ x f →
          Function.Surjective (MvPolynomial.eval₂Hom φ₂ ((Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) ∘ x)) ∧
            IsCharacteristicSystem (D₂ ⧸ P.map θ) φ₂ ((Ideal.quotientMap (P.map θ) θ Ideal.le_comap_map) ∘ x)
              (f.map (MvPowerSeries.map j)) := by
  obtain ⟨n, φ₁, hφ₁, -⟩ := ClassDD.exists_isReductionProjection hQ₁
  obtain ⟨hDD, φ₂, j, hφ₂, hsep, hcomp, htr, -⟩ :=
    logBaseChangeQuot_sep_of ρ hι₁ hι₂ hflat hθ hS hj hp P hPm hpP hQ₁ φ₁ hφ₁
  exact ⟨hDD, n, φ₁, φ₂, j, hφ₁, hφ₂, hsep, hcomp, htr⟩

end BaseChangeQuot

end LargeCharacteristic.Mixed

end
