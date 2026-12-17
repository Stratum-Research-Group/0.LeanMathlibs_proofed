import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.CyclicArtinSchreier
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.GaloisPGroup

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isPGroup_galoisGroup {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [hpf : Fact p.Prime] [CharP k p]
    (hw : trivialValuation k Ω w) : LocalUniformization.IsPGroupExtension k Ω w p := by
  intro E L hG hEL hsep hne hdiv hres
  have hp := hpf.out
  obtain ⟨a, haL, haE⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hEL hne)
  have has : IsSeparable E a := hsep a haL
  have hai : IsIntegral E a := has.isIntegral
  set f := minpoly E a with hf
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField E Ω, M = IntermediateField.adjoin E (f.rootSet Ω) :=
    ⟨_, rfl⟩
  haveI hspl : IsSplittingField E M f := by
    rw [hM]; exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional E M := IsSplittingField.finiteDimensional M f
  haveI : IsGalois E M := IsGalois.of_separable_splitting_field (p := f) has
  have haM : a ∈ M := hM ▸ IntermediateField.subset_adjoin _ _
    ((mem_rootSet).mpr ⟨minpoly.ne_zero hai, minpoly.aeval E a⟩)
  set a' : M := ⟨a, haM⟩ with ha'
  obtain ⟨K, hK⟩ : ∃ K : IntermediateField E M, K = IntermediateField.adjoin E {a'} := ⟨_, rfl⟩
  have hPG : IsPGroup p (M ≃ₐ[E] M) := galoisGroup_isPGroup hw E hG hdiv hres M
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (M ≃ₐ[E] M), H = K.fixingSubgroup := ⟨_, rfl⟩
  have hHtop : H ≠ ⊤ := by
    intro h
    have hKb : K = ⊥ := by
      rw [← IsGalois.fixedField_fixingSubgroup K, ← hH, h, IsGalois.fixedField_top]
    have : a' ∈ (⊥ : IntermediateField E M) :=
      hKb ▸ hK ▸ IntermediateField.mem_adjoin_simple_self E a'
    obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp this
    apply haE
    have : (a : Ω) = ((algebraMap E M e : M) : Ω) := by rw [he]
    rw [this]; exact e.2
  have hKL : ∀ x : M, x ∈ IntermediateField.fixedField H → (x : Ω) ∈ L := by
    intro x hx
    rw [hH, IsGalois.fixedField_fixingSubgroup] at hx
    have hmap : (x : Ω) ∈ K.map M.val := by
      rw [← SetLike.mem_coe, IntermediateField.coe_map]; exact ⟨_, hx, rfl⟩
    rw [hK, IntermediateField.adjoin_map, Set.image_singleton] at hmap
    have hle : IntermediateField.adjoin E {M.val a'} ≤ IntermediateField.extendScalars hEL :=
      IntermediateField.adjoin_simple_le_iff.mpr (by
        rw [IntermediateField.mem_extendScalars]; exact haL)
    have := hle hmap
    rwa [IntermediateField.mem_extendScalars] at this
  obtain ⟨N, hNc, hHN⟩ := (eq_top_or_exists_le_coatom H).resolve_left hHtop
  haveI hNn : N.Normal := Subgroup.NormalizerCondition.normal_of_coatom N
    (Group.normalizerCondition_of_isNilpotent (h := hPG.isNilpotent)) hNc
  set F₀ : IntermediateField E M := IntermediateField.fixedField N with hF₀
  have hker : (AlgEquiv.restrictNormalHom F₀ : (M ≃ₐ[E] M) →* _).ker = N := by
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  obtain ⟨τ, hτo, hτall⟩ := isCyclic_quotient hPG (AlgEquiv.restrictNormalHom F₀)
    (AlgEquiv.restrictNormalHom_surjective M) N hNc hker
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  haveI : CharP F₀ p := charP_of_injective_algebraMap (algebraMap E F₀).injective p
  obtain ⟨θ, hθ⟩ := Algebra.trace_surjective E F₀ 1
  have hsum1 : ∑ n ∈ Finset.range p, (τ ^ n) θ = 1 := by
    have h := trace_eq_sum_automorphisms (K := E) (L := F₀) θ
    rw [hθ, map_one] at h
    rw [h]
    refine Finset.sum_nbij (fun n => τ ^ n) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro x hx y hy hxy
      exact pow_injOn_Iio_orderOf (Set.mem_Iio.mpr (hτo ▸ Finset.mem_range.mp hx))
        (Set.mem_Iio.mpr (hτo ▸ Finset.mem_range.mp hy)) hxy
    · intro σ _
      obtain ⟨n, hn, hσ⟩ := hτall σ
      exact ⟨n, by simpa using hn, hσ⟩
  have hτp : τ ^ p = 1 := hτo ▸ pow_orderOf_eq_one τ
  obtain ⟨y, hτy, hτz⟩ := artinSchreier_approx τ hτp θ hsum1
  obtain ⟨z, hz⟩ : ∃ z : F₀, z = y ^ p - y := ⟨_, rfl⟩
  rw [← hz] at hτz
  have hpowz : ∀ n : ℕ, (τ ^ n) z = z := by
    intro n
    induction n with
    | zero => rw [pow_zero, AlgEquiv.one_apply]
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hτz]
  have hzbot : z ∈ (⊥ : IntermediateField E F₀) := by
    refine (IsGalois.mem_bot_iff_fixed z).mpr fun σ => ?_
    obtain ⟨n, -, hn⟩ := hτall σ
    rw [← hn]; exact hpowz n
  obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp hzbot
  have coeE : ∀ e : E, (((algebraMap E F₀ e : F₀) : M) : Ω) = (e : Ω) := by
    intro e
    rw [IntermediateField.coe_algebraMap_apply, IntermediateField.coe_algebraMap_apply,
      IntermediateField.algebraMap_apply]
  refine ⟨((y : M) : Ω), ?_, ?_, ?_⟩
  · have hyH : (y : M) ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact (IntermediateField.mem_fixedField_iff _ _).mp y.2 σ (hHN hσ)
    exact hKL _ hyH
  · intro hyE
    have hye : y = algebraMap E F₀ ⟨_, hyE⟩ := by
      apply Subtype.ext; apply Subtype.ext; rw [coeE]
    have h1 := hτy
    rw [hye, AlgEquiv.commutes] at h1
    have : (1 : F₀) = 0 := by linear_combination -h1
    exact one_ne_zero this
  · have hzΩ : (((z : F₀) : M) : Ω) = (e : Ω) := by rw [← he, coeE]
    have : ((y : M) : Ω) ^ p - ((y : M) : Ω) = (((z : F₀) : M) : Ω) := by
      rw [hz]; norm_cast
    rw [this, hzΩ]; exact e.2

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
