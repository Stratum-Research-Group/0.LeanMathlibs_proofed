import Foliation.AllRanks.Local.Slicing.SliceRestrictionIndependence

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
variable {n ρ : ℕ}

omit [CharZero k] in

theorem derivation_eq_zero_of_eq_zero_on_sliceField [CharZero k] (hj : P.IsSliceMap jH) (θ : Derivation k EH EH) (h : ∀ a : P.sliceField jH, θ a = 0) :
    θ = 0 := by
  haveI : CharZero (P.sliceField jH) := charZero_of_injective_algebraMap (algebraMap k (P.sliceField jH)).injective
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  exact Algebra.derivation_eq_zero_of_isAlgebraic (E := P.sliceField jH) θ (fun c => h c) (hj.2.2.isAlgebraic a)

theorem exists_derivation_extending_sliceField (hj : P.IsSliceMap jH) (d : Derivation k (P.sliceField jH) (P.sliceField jH)) :
    ∃ θ : Derivation k EH EH, ∀ a : P.sliceField jH, θ (a : EH) = ((d a : P.sliceField jH) : EH) := by
  haveI : Algebra.IsAlgebraic (P.sliceField jH) EH := hj.2.2
  obtain ⟨θ, hθ⟩ := CodimOne.PowerSeries.exists_derivation_extend_of_isAlgebraic (P.sliceField jH) ((Algebra.linearMap (P.sliceField jH) EH).compDer d)
  exact ⟨θ, fun a => by simpa using hθ a⟩

theorem span_restrictions_sliceTangentDerivations_eq_extendedFoliation (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) :
    extendedFoliation (P.sliceField jH) (P.sliceFoliation jH) = Submodule.span EH {δ | ∃ θ ∈ P.sliceTangentDerivations, P.RestrictsToSlice jH θ δ} := by
  set T : Set (Derivation k EH EH) := {δ | ∃ θ ∈ P.sliceTangentDerivations, P.RestrictsToSlice jH θ δ}
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro η ⟨D', hD', hη⟩
    have key : ∀ D' ∈ P.sliceFoliation jH, ∃ ζ ∈ Submodule.span EH T, ∀ a : P.sliceField jH, ζ (a : EH) = ((D' a : P.sliceField jH) : EH) := by
      intro D' hD'
      induction hD' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨θ, hθ, c, -, δ', hδ', he⟩ := hx
        exact ⟨(laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ • δ', Submodule.smul_mem _ _ (Submodule.subset_span ⟨θ, hθ, hδ'⟩),
          fun a => (he a).symm⟩
      | zero => exact ⟨0, zero_mem _, fun a => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, e1⟩ := hx
        obtain ⟨b, hb, e2⟩ := hy
        exact ⟨a + b, add_mem ha hb, fun z => by rw [Derivation.add_apply, e1, e2]; rfl⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, e1⟩ := hx
        exact ⟨(r : EH) • a, Submodule.smul_mem _ _ ha, fun z => by rw [Derivation.smul_apply, e1]; rfl⟩
    obtain ⟨ζ, hζ, e⟩ := key D' hD'
    have : η - ζ = 0 := derivation_eq_zero_of_eq_zero_on_sliceField P jH hj _ fun a => by rw [Derivation.sub_apply, hη a, e a, sub_self]
    rw [sub_eq_zero.1 this]; exact hζ
  · refine Submodule.span_le.2 ?_
    rintro δ ⟨θ, hθ, hδ⟩
    exact restrictsToSlice_mem_extendedFoliation P jH hP hj hθ hδ

end

open Statement.RationalCharts

open Slicing in

theorem sliceFoliationFinrankEq {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    SliceFoliationFinrankEq k Ω := by
  classical
  intro n ρ E _ _ D P hP _ EH _ _ jH hj
  obtain ⟨m, rfl⟩ : ∃ m, ρ = m + 1 := ⟨ρ - 1, by have := hP.1.ρ1; omega⟩
  rw [Nat.add_sub_cancel]
  set T : Set (Derivation k EH EH) := {δ | ∃ θ ∈ P.sliceTangentDerivations, P.RestrictsToSlice jH θ δ} with hTdef
  have hFE := span_restrictions_sliceTangentDerivations_eq_extendedFoliation P jH hP hj
  obtain ⟨hfdT, hdimT⟩ := finrank_span_eq_of_maxLinearIndependent (K := EH) T m
    (fun f hf hli => by
      choose θ hθ hR using hf
      obtain ⟨b, hb, ⟨i, hi⟩, hrel⟩ := exists_primitive_relation_sliceTangentDerivations P jH hP hj θ hθ
      have hz : ∑ i, P.sliceMapExtendByZero jH (b i) • f i = 0 := by
        apply derivation_ext_of_eqOn_sliceScaledNormalization P jH hj
        intro w hw
        obtain ⟨o, ho, rfl⟩ := (mem_sliceScaledNormalization_iff P jH).1 hw
        have hoR := o.2
        have htR : ∀ i, θ i o ∈ P.chart.R := fun i => scaledBoundaryNormalization_le_R P hP ((hθ i).1.2.1 _ ho)
        rw [derivation_finset_sum_apply, Derivation.zero_apply]
        simp only [Derivation.smul_apply, smul_eq_mul]
        have e2 : ∀ i, P.sliceMapExtendByZero jH (b i) * f i (jH o) = P.sliceMapExtendByZero jH (b i * θ i o) := by
          intro i
          rw [← sliceMapExtendByZero_coe, hR i _ ho hoR (htR i), sliceMapExtendByZero_mul P jH (scaledBoundaryNormalization_le_R P hP (hb i)) (htR i)]
        simp only [e2]
        rw [← sliceMapExtendByZero_sum P jH Finset.univ _ (fun i _ => P.chart.R.mul_mem (scaledBoundaryNormalization_le_R P hP (hb i)) (htR i))]
        have h0 := congrArg (fun θ' : Derivation k E E => θ' o) hrel
        simp only [derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply] at h0
        rw [h0, sliceMapExtendByZero_apply_of_mem_R P jH P.chart.R.zero_mem]; exact map_zero jH
      exact hi (Fintype.linearIndependent_iff.1 hli _ hz i))
    (exists_linearIndependent_restrictions_sliceTangentDerivations P jH hP hj)
  rw [← hFE] at hfdT hdimT
  set G : Set (Derivation k EH EH) := {θ | ∃ D' ∈ P.sliceFoliation jH, ∀ a : P.sliceField jH, θ (a : EH) = ((D' a : P.sliceField jH) : EH)}
    with hGdef
  have hFEG : extendedFoliation (P.sliceField jH) (P.sliceFoliation jH) = Submodule.span EH G := rfl
  have key := finrank_span_eq_of_maxLinearIndependent (K := P.sliceField jH) (P.sliceFoliation jH : Set (Derivation k (P.sliceField jH) (P.sliceField jH))) m
    (fun f hf hli => by
      choose η hη using fun i => exists_derivation_extending_sliceField P jH hj (f i)
      have hηFE : ∀ i, η i ∈ extendedFoliation (P.sliceField jH) (P.sliceFoliation jH) := fun i => Submodule.subset_span ⟨f i, hf i, hη i⟩
      have hind : LinearIndependent EH η := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have := eq_zero_of_sum_mul_algebraMap_eq_zero (K := P.sliceField jH) (L := EH) (X := P.sliceField jH) (fun i a => f i a)
          (fun e he => by
            have h0 : ∑ j, e j • f j = 0 := Derivation.ext fun a => by
              rw [derivation_finset_sum_apply, Derivation.zero_apply]
              simpa only [Derivation.smul_apply, smul_eq_mul] using he a
            exact funext ((Fintype.linearIndependent_iff.1 hli) e h0))
          g (fun a => by
            have h := congrArg (fun θ : Derivation k EH EH => θ (a : EH)) hg
            simp only [derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply, hη] at h
            exact h)
        exact fun i => congrFun this i
      let η' : Fin (m + 1) → extendedFoliation (P.sliceField jH) (P.sliceFoliation jH) := fun i => ⟨η i, hηFE i⟩
      have hind' : LinearIndependent EH η' :=
        LinearIndependent.of_comp (extendedFoliation (P.sliceField jH) (P.sliceFoliation jH)).subtype hind
      have := hind'.fintype_card_le_finrank
      rw [hdimT, Fintype.card_fin] at this
      omega)
    (by
      obtain ⟨b, hbG, hspanb, hbli⟩ := exists_linearIndependent EH G
      have hspanb' : Submodule.span EH b = extendedFoliation (P.sliceField jH) (P.sliceFoliation jH) := by rw [hspanb, hFEG]
      haveI : FiniteDimensional EH (Submodule.span EH b) := by rw [hspanb']; exact hfdT
      have hbfin : b.Finite := by
        let v : b → Submodule.span EH b := fun x => ⟨x, Submodule.subset_span x.2⟩
        have hv : LinearIndependent EH v := LinearIndependent.of_comp (Submodule.span EH b).subtype hbli
        haveI : Finite b := hv.finite
        exact Set.toFinite b
      haveI : Fintype b := hbfin.fintype
      have hcard : Fintype.card b = m := by
        rw [← hdimT, ← hspanb', finrank_span_set_eq_card hbli, Set.toFinset_card]
      let e : Fin m ≃ b := (Fintype.equivFinOfCardEq hcard).symm
      have hD : ∀ i : Fin m, ∃ D' ∈ P.sliceFoliation jH, ∀ a : P.sliceField jH, (e i : Derivation k EH EH) (a : EH) =
          ((D' a : P.sliceField jH) : EH) := fun i => hbG (e i).2
      choose D' hD'F hD'e using hD
      refine ⟨D', hD'F, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : ∑ j, ((c j : P.sliceField jH) : EH) • (e j : Derivation k EH EH) = 0 := by
        apply derivation_eq_zero_of_eq_zero_on_sliceField P jH hj
        intro a
        rw [derivation_finset_sum_apply]
        simp only [Derivation.smul_apply, smul_eq_mul, hD'e]
        have := congrArg (fun θ : Derivation k (P.sliceField jH) (P.sliceField jH) => ((θ a : P.sliceField jH) : EH)) hc
        simp only [derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply,
          IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at this
        exact this
      have hli : LinearIndependent EH (fun j => (e j : Derivation k EH EH)) := hbli.comp e e.injective
      have := (Fintype.linearIndependent_iff.1 hli) (fun j => ((c j : P.sliceField jH) : EH)) h0 i
      exact_mod_cast this)
  rw [Submodule.span_eq] at key
  exact key.2

theorem sliceFoliationRankAndSaturation {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    SliceFoliationRankAndSaturation k Ω :=
  sliceFoliationRankAndSaturation_of_parts k Ω sliceFoliationFinrankEq sliceTangentSaturated sliceRestrictionMapsToSliceDerivations

theorem foliationSliceLemma_of_goodAtSlicePrimes {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (h6 : SliceFoliationGoodAtSlicePrimes k Ω) : SliceProperties k Ω :=
  foliationSliceLemma_of_parts k Ω completionFlatDerivationsDescription sliceFoliationRankAndSaturation h6

end Foliation.AllRanks.Local.Slicing
