import Foliation.Curves.Local.Uniformization.ValuedFieldEmbedding
import Foliation.Curves.Local.Derivations.CompletedAlgClosureOfValuation
import Foliation.Curves.Local.Derivations.ValueGroupBasisAndResidueTranscendence
import Foliation.Curves.Local.Derivations.ValueGroupSection
import Foliation.Algebra.DerivationAlgebraicExtensionStatement
import Foliation.Algebra.DerivationAlgebraicExtension
namespace Foliation.Curves.Local.Derivations end Foliation.Curves.Local.Derivations

open UniformSpace

universe u

namespace Foliation.Curves.Local.Derivations

open Derivations

theorem exists_frame_of_isStandardSetup {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
    (K : IntermediateField k Ω) (h : IsStandardSetup K) : ∃ F : MonomialFrame K, F.IsMonomialFrame := by
  obtain ⟨r, x, hxm, hx0, hli, hsp⟩ := exists_divisibleValueGroup_basis_of_isStandardSetup K h
  obtain ⟨d, t, htm, hti, htind, htalg⟩ := exists_residue_transcendenceBasis_of_isStandardSetup K h
  obtain ⟨xp, h1, h2, h3, h4, h5⟩ := exists_divisibleValueGroup_section_of_isStandardSetup K h x hxm hx0 hli hsp
  exact ⟨⟨r, d, x, t, xp⟩, ⟨hxm, hx0, hli, hsp, htm, hti, htind, htalg, h1, h2, h3, h4, h5⟩⟩

theorem mem_relAlgClosure_iff_isAlgebraic {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
    (L : IntermediateField k Ω) (x : Ω) : x ∈ relAlgClosure L ↔ IsAlgebraic L x := by
  rw [relAlgClosure, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem mem_relAlgClosure_of_mem {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
    (L : IntermediateField k Ω) {x : Ω} (hx : x ∈ L) : x ∈ relAlgClosure L := by
  rw [mem_relAlgClosure_iff_isAlgebraic]
  exact isAlgebraic_algebraMap (⟨x, hx⟩ : L)

end Foliation.Curves.Local.Derivations

namespace Foliation.Curves.Local.Uniformization

open Derivations

set_option maxHeartbeats 2000000 in
theorem _root_.Foliation.Curves.Local.Derivations.existsUltrametricEmbeddingSetup_of_derivationExtendsUniquelyAlgebraic (hDer : Algebra.DerivationExtendsUniquelyAlgebraic.{u, u, u, u}) : ExistsUltrametricEmbeddingSetup.{u} := by
  classical
  intro k K _ _ _ _ D _hD ν htriv hnt mX yX hX
  haveI : Fact (∃ f : K, f ≠ 0 ∧ ν f ≠ 0) := ⟨hnt⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : Algebra k (CompletedAlgClosure ν) := RingHom.toAlgebra ((toCompletedAlgClosure ν).comp (algebraMap k K))
  let ι : K →ₐ[k] CompletedAlgClosure ν := { toCompletedAlgClosure ν with commutes' := fun _ => rfl }
  have hια : ∀ a : K, ι a = toCompletedAlgClosure ν a := fun _ => rfl
  set K' : IntermediateField k (CompletedAlgClosure ν) := ι.fieldRange with hK'
  have hmemK' : ∀ a : K, ι a ∈ K' := fun a => AlgHom.mem_fieldRange.mpr ⟨a, rfl⟩

  have hnorm : ∀ a : K, ‖ι a‖ = expNegWithTop (ν a) := fun a => norm_toCompletedAlgClosure ν a
  have hval : ∀ a : K, a ≠ 0 → ν a = ((-Real.log ‖ι a‖ : ℝ) : WithTop ℝ) := by
    intro a ha
    have htop : ν a ≠ ⊤ := fun h => ha ((AddValuation.top_iff ν).mp h)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [hnorm, ← hr, expNegWithTop_coe, Real.log_exp, neg_neg]

  have hsetup : IsCompletedAlgClosureSetup K' := by
    refine ⟨?_, ?_, ?_, inferInstance, inferInstance, ?_⟩
    · obtain ⟨i, hi⟩ := hX.1
      refine ⟨Finset.univ.image (fun j => ι (yX j / yX i)), ?_⟩
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hK', AlgHom.fieldRange_eq_map,
        ← hX.2 i hi, IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    · intro c hc
      show ‖ι (algebraMap k K c)‖ = 1
      rw [hnorm, htriv c hc, show (0 : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) from rfl, expNegWithTop_coe,
        neg_zero, Real.exp_zero]
    · obtain ⟨f, hf0, hf⟩ := hnt
      refine ⟨ι f, hmemK' f, (map_ne_zero_iff _ ι.toRingHom.injective).mpr hf0, ?_⟩
      have htop : ν f ≠ ⊤ := fun h => hf0 ((AddValuation.top_iff ν).mp h)
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
      have hr0 : r ≠ 0 := by rintro rfl; exact hf (by rw [← hr]; rfl)
      rw [hnorm, ← hr, expNegWithTop_coe, Ne, Real.exp_eq_one_iff, neg_eq_zero]
      exact hr0
    ·
      refine (denseRange_algClosureInValuationCompletion ν).mono ?_
      rintro _ ⟨e, rfl⟩
      obtain ⟨p, hp0, hp⟩ := exists_polynomial_of_algClosureInValuationCompletion ν e
      rw [SetLike.mem_coe, mem_relAlgClosure_iff_isAlgebraic]
      let φ : WithValuationNorm ν →+* K' := ((toCompletedAlgClosure ν).codRestrict K' hmemK' : K →+* K')
      have hφ : Function.Injective φ := φ.injective
      refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hc : (algebraMap K' (CompletedAlgClosure ν)).comp φ =
          (algebraMap (AlgClosureInValuationCompletion ν) (CompletedAlgClosure ν)).comp (algebraMap (WithValuationNorm ν) (AlgClosureInValuationCompletion ν)) := RingHom.ext fun _ => rfl
      rw [hc]; exact hp
  have hStdK : IsStandardSetup K' := ⟨inferInstance, inferInstance, hsetup⟩
  obtain ⟨F, hF⟩ := exists_frame_of_isStandardSetup K' hStdK

  have hmemKa : ∀ a : K, ι a ∈ algClosureInCompletion K' := fun a => mem_relAlgClosure_of_mem K' (hmemK' a)
  let jK : K →+* algClosureInCompletion K' := (toCompletedAlgClosure ν).codRestrict (algClosureInCompletion K') hmemKa
  letI : Algebra K (algClosureInCompletion K') := jK.toAlgebra
  haveI : IsScalarTower k K (algClosureInCompletion K') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic K (algClosureInCompletion K') := by
    constructor
    intro y
    have hy : IsAlgebraic K' (y : CompletedAlgClosure ν) := (mem_relAlgClosure_iff_isAlgebraic K' y).mp y.2
    obtain ⟨p, hp0, hp⟩ := hy
    let ψ : K' →+* K := (AlgEquiv.ofInjectiveField ι).symm.toRingEquiv.toRingHom
    refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hp0, ?_⟩
    have key : (((algClosureInCompletion K').val : algClosureInCompletion K' →ₐ[k] CompletedAlgClosure ν) : algClosureInCompletion K' →+* CompletedAlgClosure ν).comp
        ((algebraMap K (algClosureInCompletion K')).comp ψ) = algebraMap K' (CompletedAlgClosure ν) := by
      ext z
      show ι (ψ z) = (z : CompletedAlgClosure ν)
      exact congrArg Subtype.val ((AlgEquiv.ofInjectiveField ι).apply_symm_apply z)
    apply Subtype.ext
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : ((Polynomial.eval₂ ((algebraMap K (algClosureInCompletion K')).comp ψ) y p : algClosureInCompletion K') : CompletedAlgClosure ν) =
        Polynomial.eval₂ ((((algClosureInCompletion K').val : algClosureInCompletion K' →ₐ[k] CompletedAlgClosure ν) : algClosureInCompletion K' →+* CompletedAlgClosure ν).comp
          ((algebraMap K (algClosureInCompletion K')).comp ψ)) (y : CompletedAlgClosure ν) p :=
      Polynomial.hom_eval₂ p ((algebraMap K (algClosureInCompletion K')).comp ψ)
        (((algClosureInCompletion K').val : algClosureInCompletion K' →ₐ[k] CompletedAlgClosure ν) : algClosureInCompletion K' →+* CompletedAlgClosure ν) y
    rw [e1, key]
    rw [Polynomial.aeval_def] at hp
    exact hp
  let D0 : Derivation k K (algClosureInCompletion K') := (Algebra.linearMap K (algClosureInCompletion K')).compDer D
  obtain ⟨D', hD', -⟩ := hDer k K (algClosureInCompletion K') (algClosureInCompletion K') D0
  refine ⟨CompletedAlgClosure ν, inferInstance, inferInstance, inferInstance, ι, F, ⟨hStdK, hF⟩, hval, D', ?_⟩
  intro a
  have h1 : (⟨ι a, hmemKa a⟩ : algClosureInCompletion K') = algebraMap K (algClosureInCompletion K') a := rfl
  have h2 := congrArg (fun E : Derivation k K (algClosureInCompletion K') => E a) hD'
  simp only [Derivation.compAlgebraMap_apply] at h2
  unfold derivationToFun
  rw [dif_pos (hmemKa a), h1, h2]
  rfl

theorem _root_.Foliation.Curves.Local.Derivations.existsUltrametricEmbeddingSetup : ExistsUltrametricEmbeddingSetup.{u} := existsUltrametricEmbeddingSetup_of_derivationExtendsUniquelyAlgebraic Algebra.derivationExtendsUniquelyAlgebraic

end Foliation.Curves.Local.Uniformization
