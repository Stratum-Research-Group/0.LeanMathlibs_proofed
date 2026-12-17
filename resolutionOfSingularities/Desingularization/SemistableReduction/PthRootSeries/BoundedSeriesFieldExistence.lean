import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.BoundedTwistClosedField
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open scoped NNReal
open MvPowerSeries (map subst HasSubst)

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma constantCoeff_subst {σ τ : Type} [Finite σ] {S : Type u} [CommRing S] (a : σ → MvPowerSeries τ S)
    (ha0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (F : MvPowerSeries σ S) :
    MvPowerSeries.constantCoeff (subst a F) = MvPowerSeries.constantCoeff F := by
  have ha := MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  have e : F = (F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)) +
      MvPowerSeries.C (MvPowerSeries.constantCoeff F) := by ring
  conv_lhs => rw [e]
  rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_C, map_add,
    MvPowerSeries.constantCoeff_subst_eq_zero ha ha0 (by simp), zero_add,
    MvPowerSeries.constantCoeff_C]
end Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing


namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem startPointExists_of_amalgamationProperty {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hA : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hB : UniversalPolydiscs.ExistsBigExtension k) (hT : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) : StartPointExists k p := by
  intro K P _ _ _ _ _ v η n t s j hj _ _ _ Y W
  obtain ⟨E, N, ⟨Z⟩, hsm⟩ := existsBoundedSeriesField_of_amalgamationProperty hA hB P Y.T.KK Y.T.big Y.T.closed
  haveI : CompleteSpace E.Q := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete E.big.sph
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  let ι : Y.T.KK →+* Y.T.KK.map (E.i : P →+* E.Q) := (equivMap (E.i : P →+* E.Q) Y.T.KK).toRingHom
  have hι : ∀ x, ‖ι x‖ = ‖x‖ := fun x => E.iso x
  let ι' : Y.T.K' →+* Y.T.KK.map (E.i : P →+* E.Q) := ι.comp (Subfield.inclusion Y.T.le₂)
  have hι' : ∀ x, ‖ι' x‖ = ‖x‖ := fun x => E.iso x
  let ρ := boundedEval Z ι hι
  let ρ' := boundedEval Z ι' hι'
  have hρc : ∀ x : Y.T.KK, ρ (boundedC _ x) = E.i x := fun x => by rw [boundedEval_boundedC]; rfl
  have hρc' : ∀ x : Y.T.K', ρ' (boundedC _ x) = E.i x := fun x => by rw [boundedEval_boundedC]; rfl
  let b₀v : E.Q := Z.ζ ⟨PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _⟩
  have hb₀ : ρ (boundedX _) = b₀v := boundedEval_boundedX Z ι hι
  have hb₀' : ρ' (boundedX _) = b₀v := boundedEval_boundedX Z ι' hι'
  let ιi : Y.T.KK.map (E.i : P →+* E.Q) →+* Y.T.KK :=
    (equivMap (E.i : P →+* E.Q) Y.T.KK).symm.toRingHom
  have hιi : ∀ x, ‖ιi x‖ = ‖x‖ := fun x => by
    conv_rhs => rw [← (equivMap (E.i : P →+* E.Q) Y.T.KK).apply_symm_apply x]
    exact (E.iso _).symm
  have hback : ∀ f : {f : PowerSeries (Y.T.KK.map (E.i : P →+* E.Q)) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f},
      ρ ⟨map ιi f.1, isBounded_map_of_isometry ιi hιi f.2⟩ = Z.ζ f := fun f => by
    rw [boundedEval_apply]
    congr 1
    apply Subtype.ext
    show map ι (map ιi f.1) = f.1
    rw [MvPowerSeries.map_map]
    have : ι.comp ιi = RingHom.id _ :=
      RingHom.ext fun x => (equivMap (E.i : P →+* E.Q) Y.T.KK).apply_symm_apply x
    rw [this, MvPowerSeries.map_id]; rfl
  have hNd : ∀ x ∈ N, ∀ ε : ℝ, 0 < ε → ∃ f g, ‖x - ρ f / ρ g‖ < ε := fun x hx ε hε => by
    obtain ⟨f, g, h⟩ := Z.dense x hx ε hε
    refine ⟨⟨map ιi f.1, isBounded_map_of_isometry ιi hιi f.2⟩, ⟨map ιi g.1, isBounded_map_of_isometry ιi hιi g.2⟩, ?_⟩
    rw [hback, hback]; exact h
  let w0 : (Fin n ⊕ Fin 0) ⊕ Fin 1 → N :=
    Sum.elim (fun i => ⟨ρ (boundedC _ (Y.T.ε i)), boundedEval_mem Z ι hι _⟩) (fun _ => ⟨b₀v, Z.mem _⟩)
  have hw0 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p w0 := isAlmostOrthogonalPBasis_of_boundedEval Z ι hι Y.T.ε Y.T.opbK (RingHom.id _) (fun _ => rfl)
    Function.surjective_id N Z.closed (boundedEval_mem Z ι hι) hNd w0 (fun i => rfl) (fun a => hb₀.symm)
  let e : Fin n ⊕ Fin 1 ≃ (Fin n ⊕ Fin 0) ⊕ Fin 1 :=
    Equiv.sumCongr (Equiv.sumEmpty (Fin n) (Fin 0)).symm (Equiv.refl _)
  let ε : Fin n ⊕ Fin 1 → N := fun m => w0 (e m)
  have hε : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε := isAlmostOrthogonalPBasis_reindex e hw0
  let Kb := closedFieldOfImage ρ'
  have hKbN : Kb ≤ N := closedFieldOfImage_le ρ' N Z.closed (boundedEval_mem Z ι' hι')
  have hb₀Kb : b₀v ∈ Kb := hb₀' ▸ mem_closedFieldOfImage ρ' (boundedX _)
  obtain ⟨hΘiso, hΘs⟩ := isometry_and_surjective_boundedTwist_neg_one W.ψ W.le W.const W.iter
  let Θ := boundedTwist W.ψ W.le (-1) (by simp)
  let κ : Y.T.K' →+* E.Q := ρ'.comp (Θ.comp (boundedC _))
  let we : Fin (j + 1) ⊕ Fin 1 → Kb :=
    Sum.elim (fun i => ⟨ρ' (boundedC _ (Y.T.u i)), mem_closedFieldOfImage _ _⟩) (fun _ => ⟨b₀v, hb₀Kb⟩)
  have hwe : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p we := isAlmostOrthogonalPBasis_of_boundedEval Z ι' hι' Y.T.u Y.T.opb (RingHom.id _) (fun _ => rfl)
    Function.surjective_id Kb (isClosed_closedFieldOfImage _) (mem_closedFieldOfImage _) (exists_norm_sub_div_lt_of_mem_closedFieldOfImage _) we (fun i => rfl)
    (fun a => hb₀'.symm)
  let ws : Fin (j + 1) ⊕ Fin 1 → Kb :=
    Sum.elim (fun i => ⟨κ (Y.T.u i), mem_closedFieldOfImage _ _⟩) (fun _ => ⟨b₀v, hb₀Kb⟩)
  have hws : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ws := isAlmostOrthogonalPBasis_of_boundedEval Z ι' hι' Y.T.u Y.T.opb Θ hΘiso hΘs Kb (isClosed_closedFieldOfImage _)
    (mem_closedFieldOfImage _) (exists_norm_sub_div_lt_of_mem_closedFieldOfImage _) ws (fun i => rfl) (fun a => by
      show b₀v = ρ' (Θ (boundedX _))
      rw [boundedTwist_boundedX]; exact hb₀'.symm)
  obtain ⟨T0, hT0, -⟩ := hT N (Fin n ⊕ Fin 1) ε hε
  let tay : N →+* MvPowerSeries (Fin n ⊕ Fin 1) E.Q := (map N.subtype).comp T0
  let j0 : Y.T.KK →+* N := (ρ.comp (boundedC _)).codRestrict N (fun x => boundedEval_mem Z ι hι _)
  have hj0 : ∀ x, (j0 x : E.Q) = E.i x := hρc
  let a : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 1) E.Q :=
    Sum.elim (fun m => (MvPowerSeries.X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) E.Q))
      Fin.elim0
  have ha0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0 := fun i => by
    rcases i with i | i
    · exact MvPowerSeries.constantCoeff_X _
    · exact i.elim0
  have ha : HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  have htay0 : ∀ x : Y.T.KK, tay (j0 x) = subst a (map (E.i : P →+* E.Q) (Y.T.taylor x)) := by
    have h := ringHom_ext_of_constantCoeff_of_pBasis (F := Y.T.KK) (S := E.Q) Y.T.ε (fun x => Y.T.opbK.1 x) (tay.comp j0)
      ((MvPowerSeries.substAlgHom ha).toRingHom.comp ((map (E.i : P →+* E.Q)).comp Y.T.taylor))
      (fun x => by
        show MvPowerSeries.constantCoeff (map N.subtype (T0 (j0 x))) =
          MvPowerSeries.constantCoeff
            (MvPowerSeries.substAlgHom ha (map (E.i : P →+* E.Q) (Y.T.taylor x)))
        rw [MvPowerSeries.coe_substAlgHom, Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.constantCoeff_subst a ha0, MvPowerSeries.constantCoeff_map,
          MvPowerSeries.constantCoeff_map, hT0.const, Y.T.constantCoeff_taylor]
        exact hj0 x)
      (fun m => by
        rcases m with m | m
        · show map N.subtype (T0 (ε (Sum.inl m))) =
            MvPowerSeries.substAlgHom ha (map (E.i : P →+* E.Q) (Y.T.taylor (Y.T.ε (Sum.inl m))))
          rw [hT0.gen, Y.T.taylor_ambientCoords, MvPowerSeries.coe_substAlgHom, map_add, map_add,
            MvPowerSeries.map_C, MvPowerSeries.map_C, MvPowerSeries.map_X, MvPowerSeries.map_X,
            MvPowerSeries.subst_add ha, MvPowerSeries.subst_C, MvPowerSeries.subst_X ha]
          have h1 : N.subtype (ε (Sum.inl m)) = (E.i : P →+* E.Q) (Y.T.ε (Sum.inl m)) := hρc _
          rw [h1]; rfl
        · exact m.elim0)
    intro x
    have := RingHom.congr_fun h x
    simpa [MvPowerSeries.coe_substAlgHom] using this
  have hκ : ∀ x, ((Θ (boundedC _ x) : Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries _) : PowerSeries Y.T.K') = rescaledMap W.ψ (-1) x :=
    coe_boundedTwist_boundedC W.ψ W.le (-1) (by simp)
  have hb₀eq : ∀ f : {f : PowerSeries (Y.T.KK.map (E.i : P →+* E.Q)) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f},
      f.1 = PowerSeries.X → Z.ζ f = ((⟨b₀v, Z.mem _⟩ : N) : E.Q) := fun f hf => by
    show Z.ζ f = b₀v
    congr 1; exact Subtype.ext hf
  have hκeq : ∀ (x : Y.T.K') (f : {f : PowerSeries (Y.T.KK.map (E.i : P →+* E.Q)) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}),
      (∀ m, ((PowerSeries.coeff m f.1 : Y.T.KK.map (E.i : P →+* E.Q)) : E.Q) =
        (-1) ^ m * E.i (PowerSeries.coeff m (W.ψ x) : Y.T.K')) → κ x = Z.ζ f := fun x f hf => by
    show ρ' (Θ (boundedC _ x)) = Z.ζ f
    rw [boundedEval_apply]
    congr 1
    apply Subtype.ext
    refine PowerSeries.ext fun m => Subtype.ext ?_
    show ((ι' (PowerSeries.coeff m ((Θ (boundedC _ x) : Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries _) : PowerSeries Y.T.K'))) : E.Q) = _
    rw [hf m, hκ, coeff_rescaledMap]
    show (E.i : P →+* E.Q) ((((-1 : Y.T.K') ^ m * PowerSeries.coeff m (W.ψ x) : Y.T.K')) : P) = _
    push_cast
    rw [map_mul, map_pow, map_neg, map_one]
  have hκiso : ∀ x, ‖κ x‖ = ‖x‖ := fun x => by
    show ‖ρ' (Θ (boundedC _ x))‖ = ‖x‖
    rw [norm_boundedEval, hΘiso]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C x
  have hKbmem : ∀ f : {f : PowerSeries (Y.T.KK.map (E.i : P →+* E.Q)) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f},
      (∀ m, ∃ x : Y.T.K',
        ((PowerSeries.coeff m f.1 : Y.T.KK.map (E.i : P →+* E.Q)) : E.Q) = E.i x) →
      Z.ζ f ∈ Kb := fun f hf => by
    choose x hx using hf
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.mk x) := isBounded_of_norm_coeff_le (C := Desingularization.NonarchimedeanAnalysis.supNorm f.1) fun m => by
      rw [PowerSeries.coeff_mk]
      calc ‖x m‖ = ‖(E.i : P →+* E.Q) (x m : P)‖ := (E.iso _).symm
        _ = ‖PowerSeries.coeff m f.1‖ := by
          rw [show ‖((E.i : P →+* E.Q) (x m : P))‖ = ‖E.i (x m : P)‖ from rfl, ← hx m]; rfl
        _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f.1 := Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.norm_coeff_le_supNorm f.2 m
    have h2 : ρ' ⟨PowerSeries.mk x, hb⟩ = Z.ζ f := by
      rw [boundedEval_apply]
      congr 1
      apply Subtype.ext
      refine PowerSeries.ext fun m => Subtype.ext ?_
      show ((ι' (PowerSeries.coeff m (PowerSeries.mk x))) : E.Q) = _
      rw [PowerSeries.coeff_mk, hx m]; rfl
    rw [← h2]; exact mem_closedFieldOfImage _ _
  have hKbdense : ∀ x ∈ Kb, ∀ e : ℝ, 0 < e →
      ∃ f g : {f : PowerSeries (Y.T.KK.map (E.i : P →+* E.Q)) // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f},
      (∀ m, (∃ y : Y.T.K',
          ((PowerSeries.coeff m f.1 : Y.T.KK.map (E.i : P →+* E.Q)) : E.Q) = E.i y) ∧
        ∃ y : Y.T.K',
          ((PowerSeries.coeff m g.1 : Y.T.KK.map (E.i : P →+* E.Q)) : E.Q) = E.i y) ∧
      ‖x - Z.ζ f / Z.ζ g‖ < e := fun x hx e he => by
    obtain ⟨f0, g0, h⟩ := exists_norm_sub_div_lt_of_mem_closedFieldOfImage ρ' x hx e he
    exact ⟨⟨map ι' f0.1, isBounded_map_of_isometry ι' hι' f0.2⟩, ⟨map ι' g0.1, isBounded_map_of_isometry ι' hι' g0.2⟩,
      fun m => ⟨⟨PowerSeries.coeff m f0.1, rfl⟩, ⟨PowerSeries.coeff m g0.1, rfl⟩⟩, h⟩
  have htc : ∀ x, MvPowerSeries.constantCoeff (tay x) = x := fun x => by
    show MvPowerSeries.constantCoeff (map N.subtype (T0 x)) = x
    rw [MvPowerSeries.constantCoeff_map, hT0.const]; rfl
  have htε : ∀ m, tay (ε m) = MvPowerSeries.C (ε m : E.Q) + MvPowerSeries.X m := fun m => by
    show map N.subtype (T0 (ε m)) = _
    rw [hT0.gen, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]; rfl
  have htle : ∀ x I, ‖MvPowerSeries.coeff I (tay x)‖ ≤ ‖x‖ := fun x I => by
    show ‖MvPowerSeries.coeff I (map N.subtype (T0 x))‖ ≤ _
    rw [MvPowerSeries.coeff_map]; exact hT0.le x I
  have htmem : ∀ x I, MvPowerSeries.coeff I (tay x) ∈ N := fun x I => by
    show MvPowerSeries.coeff I (map N.subtype (T0 x)) ∈ N
    rw [MvPowerSeries.coeff_map]; exact (MvPowerSeries.coeff I (T0 x)).2
  have htay₀ : ∀ (x : Y.T.KK) (x' : N), (x' : E.Q) = E.i x →
      tay x' = subst a (map (E.i : P →+* E.Q) (Y.T.taylor x)) :=
    fun x x' hx' => by
      have : x' = j0 x := Subtype.ext (hx'.trans (hj0 x).symm)
      rw [this]; exact htay0 x
  exact ⟨FlowStartData.mk E _ rfl N Z hsm ⟨b₀v, Z.mem _⟩ hb₀eq κ hκeq hκiso Kb hKbN (isClosed_closedFieldOfImage _) hKbmem
    hKbdense ws ⟨fun i => rfl, fun a => rfl⟩ hws we ⟨fun i => hρc' _, fun a => rfl⟩ hwe ε
    ⟨fun m => hρc _, fun a => rfl⟩ hε tay htc htε htle htmem htay₀⟩

end Desingularization.SemistableReduction.ArtinSchreierDiscs
