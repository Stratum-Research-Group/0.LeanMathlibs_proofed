import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartOfCoordinateCount
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatOfFormallySmooth
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace RecentredToricChart
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

set_option maxHeartbeats 1600000 in
theorem toricChartOfRecentredChart_of_rankAddNumVarsEq (hCnt : RankAddNumVarsEqDimAddPDegree Λ) (hM : ToricChartCriterion.ToricChartOfUnitFaceQuotient.{u}) : ToricChartCriterion.ToricChartOfRecentredChart Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ A' P _ r c rb f Q e α y pb σ γ g hp _hfg hQ hα hQA hyA hrb _hpbσ
    hsplit hbij hker hg hαN hΔ hU Tb
  classical
  let u : Fin f → A'ˣ := fun i => unitOfMemOfInvMem A' (∏ j, e j ^ (g i) j) (hg i)
  have hu : ∀ i, ((u i : A') : K) = unitMonomial e (g i) := fun i => rfl
  have hmemQb : ∀ q ∈ Q, pb q ∈ Q.map pb := fun q hq => AddSubmonoid.mem_map_of_mem pb hq
  have hsplitA : ∀ q (hq : q ∈ Q), (⟨unitMonomial e q, hQA q hq⟩ : A') =
      ⟨unitMonomial (ToricChartCriterion.recentredUnits e σ) (pb q), Tb.emem _ (hmemQb q hq)⟩ * ((∏ i, u i ^ γ q i : A'ˣ) : A') :=
    fun q hq => Subtype.ext (unitMonomial_eq_recentredUnits_mul_prod A' e pb σ γ g hsplit u hu q)
  have hIeq : Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A')} =
      Ideal.span {(⟨unitMonomial (ToricChartCriterion.recentredUnits e σ) (pb α), Tb.emem (pb α) Tb.αint.1⟩ : A')} := by
    rw [hsplitA α hα.1, Ideal.span_singleton_mul_right_unit (Units.isUnit _)]
  have hNb : unitMonomial (ToricChartCriterion.recentredUnits e σ) (pb α) ∈ nonUnitsIn (localizationAt A' P) := by
    have hUU : (((∏ i, u i ^ γ α i : A'ˣ) : A') : K) * ((((∏ i, u i ^ γ α i)⁻¹ : A'ˣ) : A') : K) = 1 :=
      congrArg Subtype.val (∏ i, u i ^ γ α i).mul_inv
    have h2 : unitMonomial (ToricChartCriterion.recentredUnits e σ) (pb α) = unitMonomial e α * ((((∏ i, u i ^ γ α i)⁻¹ : A'ˣ) : A') : K) := by
      rw [unitMonomial_eq_recentredUnits_mul_prod A' e pb σ γ g hsplit u hu α, mul_assoc, hUU, mul_one]
    rw [h2]
    exact mul_mem_nonUnitsIn _ _ _ hαN (le_localizationAt A' P (SetLike.coe_mem _)) (right_ne_zero_of_mul_eq_one hUU)
  have hcnt := hCnt p κ red ee m sb t ph hB K A' P (Q.map pb) (ToricChartCriterion.recentredUnits e σ) (pb α) Tb (r + c) hp hNb hΔ
  have hc : Tb.c = f + c := by omega
  have hJ : Ideal.span {((p : ℕ) : Tb.S), Tb.T.interiorCharacter} ≤ (⊥ : Ideal Tb.S).jacobson := by
    haveI hcc : IsAdicComplete (Ideal.span {((p : ℕ) : Tb.S), Tb.T.interiorCharacter}) Tb.S := Tb.T.isAdicComplete_span_p_interiorCharacter
    exact IsAdicComplete.le_jacobson_bot (I := Ideal.span {((p : ℕ) : Tb.S), Tb.T.interiorCharacter})
  have hFFmem : Tb.T.definingElement ∈ Ideal.span {((p : ℕ) : Tb.S), Tb.T.interiorCharacter} := by
    refine Ideal.mem_span_pair.mpr ⟨1, -Tb.T.g, ?_⟩
    unfold ToricChart.definingElement; ring
  have hFFJ : Ideal.span {Tb.T.definingElement} ≤ (⊥ : Ideal Tb.S).jacobson :=
    (Ideal.span_singleton_le_iff_mem _).mpr (hJ hFFmem)
  choose s0 hs0 using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {Tb.T.definingElement}) (Tb.O.ι (u i : A'))
  have hs0u : ∀ i, IsUnit (s0 i) := fun i => isUnit_of_isUnit_quotientMk_of_le_jacobson hFFJ _ (by rw [hs0 i]; exact (u i).isUnit.map _)
  let ut : Fin f → Tb.Sˣ := fun i => (hs0u i).unit
  have hut : ∀ i, Ideal.Quotient.mk (Ideal.span {Tb.T.definingElement}) (ut i : Tb.S) = Tb.O.ι (u i : A') := fun i => by
    show Ideal.Quotient.mk _ ((hs0u i).unit : Tb.S) = _
    rw [IsUnit.unit_spec]; exact hs0 i
  choose yt hyt using fun j => Ideal.Quotient.mk_surjective (I := Ideal.span {Tb.T.definingElement}) (Tb.O.ι ⟨y j, hyA j⟩)
  let wt : Fin (f + c) → Tb.S := Fin.append (fun i => (ut i : Tb.S)) yt
  let ws : Fin Tb.c → Tb.S := fun j => wt (Fin.cast hc j)
  have hwsu : ∀ i, ws (Fin.cast hc.symm (Fin.castAdd c i)) = ut i := fun i => by simp [ws, wt]
  have hwsy : ∀ j, ws (Fin.cast hc.symm (Fin.natAdd f j)) = yt j := fun j => by simp [ws, wt]
  clear_value ws wt ut
  have hUm : ∀ i, Units.map (Tb.O.ι : A' →* Tb.S ⧸ Ideal.span {Tb.T.definingElement}) (u i) =
      Units.map (Ideal.Quotient.mk (Ideal.span {Tb.T.definingElement}) : Tb.S →* Tb.S ⧸ Ideal.span {Tb.T.definingElement}) (ut i) :=
    fun i => Units.ext (hut i).symm
  have hιq : ∀ q (hq : q ∈ Q), Tb.O.ι ⟨unitMonomial e q, hQA q hq⟩ = Ideal.Quotient.mk _
      (Tb.T.χ (Multiplicative.ofAdd ⟨pb q, hmemQb q hq⟩) * ((∏ i, ut i ^ γ q i : Tb.Sˣ) : Tb.S)) := by
    intro q hq
    rw [hsplitA q hq, map_mul Tb.O.ι, Tb.echi ⟨pb q, hmemQb q hq⟩, map_mul (Ideal.Quotient.mk (Ideal.span {Tb.T.definingElement})),
      map_prod_units_zpow Tb.O.ι, map_prod_units_zpow (Ideal.Quotient.mk (Ideal.span {Tb.T.definingElement}))]
    simp only [hUm]
  obtain ⟨φ1, hc1, -⟩ := Tb.T.flat1
  have hθ : ∀ q : Q.map pb, (φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single q 1) =
      Ideal.Quotient.mk _ (Tb.T.χ (Multiplicative.ofAdd q)) := fun q => hc1.1 q
  have hθx : (φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1) =
      Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)}) Tb.T.interiorCharacter := hθ _
  have hxj : (φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1) ∈
      (⊥ : Ideal (Tb.S ⧸ Ideal.span {((p : ℕ) : Tb.S)})).jacobson := by
    rw [hθx]
    exact map_mem_jacobson_bot_of_surjective _ Ideal.Quotient.mk_surjective _
      (hJ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hp0 : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)}) ((p : ℕ) : Tb.S) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hCα : Ideal.Quotient.mk (Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)})
      (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)}) Tb.T.interiorCharacter) = 0 := by
    rw [← hθx]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hle : Ideal.span {((p : ℕ) : Tb.S), Tb.T.interiorCharacter} ≤ RingHom.ker ((Ideal.Quotient.mk (Ideal.span
        {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)})).comp (Ideal.Quotient.mk (Ideal.span
          {((p : ℕ) : Tb.S)}))) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · show (Ideal.Quotient.mk (Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)})) ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)})) ((p : ℕ) : Tb.S)) = 0
        rw [hp0, map_zero]
      · exact hCα
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Tb.S ⧸ Ideal.span {Tb.T.definingElement} →+* (Tb.S ⧸ Ideal.span {((p : ℕ) : Tb.S)}) ⧸
      Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)},
      ∀ s : Tb.S, ρ (Ideal.Quotient.mk _ s) = (Ideal.Quotient.mk (Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)})) ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)})) s) :=
    ⟨Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)})).comp (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)}))) (fun a ha =>
      RingHom.mem_ker.mp (hle ((Ideal.span_singleton_le_iff_mem _).mpr hFFmem ha))), fun s => rfl⟩
  have hρα : ∀ a ∈ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A')}, ρ (Tb.O.ι a) = 0 := by
    intro a ha
    rw [hIeq] at ha
    have h1 := Ideal.mem_map_of_mem Tb.O.ι ha
    rw [Tb.O.hπ] at h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h1
    rw [← hb, map_mul ρ, hρ, hCα, mul_zero]
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : A' ⧸ Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A')} →+*
      (Tb.S ⧸ Ideal.span {((p : ℕ) : Tb.S)}) ⧸ Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)},
      ∀ a, ψ (Ideal.Quotient.mk _ a) = ρ (Tb.O.ι a) :=
    ⟨Ideal.Quotient.lift _ (ρ.comp Tb.O.ι) hρα, fun a => rfl⟩
  have hψ : ∀ z, ∃ a s, IsUnit (ψ s) ∧ z * ψ s = ψ a := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective
      (I := Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)}) z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {((p : ℕ) : Tb.S)}) z
    obtain ⟨x, z', h⟩ := (Tb.O.modπ 1).1 s
    refine ⟨Ideal.Quotient.mk (Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A')}) x, 1, (map_one ψ).symm ▸ isUnit_one, ?_⟩
    rw [map_one ψ, mul_one, hψdef]
    have h2 := congrArg ρ h
    rw [map_sub ρ, hρ, hρ, pow_one, map_mul (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)})),
      map_mul (Ideal.Quotient.mk (Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)})),
      hCα, zero_mul, sub_eq_zero] at h2
    exact h2
  have hUC := ToricChartCriterion.span_D_map_eq_top_of_span_D_localization ψ hψ (Ideal.Quotient.mk _ '' ToricChartCriterion.monomialParameterSet A' Q e y)
    (fun ω => ⟨1, by rw [map_one]; exact isUnit_one, by rw [one_smul]; exact hU ω⟩)
  have hGen : ∀ z ∈ ψ '' (Ideal.Quotient.mk _ '' ToricChartCriterion.monomialParameterSet A' Q e y),
      (∃ (r : AddMonoidAlgebra (ZMod p) (Q.map pb)) (k : Fin f → ℤ), z = (Ideal.Quotient.mk (Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)})) ((φ1.comp MvPolynomial.C) r) *
        (Ideal.Quotient.mk (Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)})) ((∏ i, (Units.map ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)})) : Tb.S →* (Tb.S ⧸ Ideal.span {((p : ℕ) : Tb.S)})) (ut i)) ^ k i : (Tb.S ⧸ Ideal.span {((p : ℕ) : Tb.S)})ˣ) : (Tb.S ⧸ Ideal.span {((p : ℕ) : Tb.S)}))) ∨
      ∃ j, z = (Ideal.Quotient.mk (Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)})) ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)})) (ws j)) := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rcases ha with ⟨q, hq, hqa⟩ | ⟨j, hja⟩
    · have ha' : a = ⟨unitMonomial e q, hQA q hq⟩ := Subtype.ext hqa
      subst ha'
      refine Or.inl ⟨AddMonoidAlgebra.single ⟨pb q, hmemQb q hq⟩ 1, γ q, ?_⟩
      rw [hψdef, hιq q hq, hρ, hθ ⟨pb q, hmemQb q hq⟩, ← map_prod_units_zpow (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)})) ut (γ q), ← map_mul (Ideal.Quotient.mk (Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)})), ← map_mul (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)}))]
    · have ha' : a = ⟨y j, hyA j⟩ := Subtype.ext hja
      subst ha'
      refine Or.inr ⟨Fin.cast hc.symm (Fin.natAdd f j), ?_⟩
      rw [hψdef, ← hyt j, hρ, hwsy]
  have hCR := span_kaehlerD_quotient_eq_top_of_monomial_generators (φ1.comp MvPolynomial.C)
    (Ideal.span {(φ1.comp MvPolynomial.C) (AddMonoidAlgebra.single Tb.T.α 1)}) (fun j => (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)})) (ws j)) _ hUC
    (fun i => Units.map ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)})) : Tb.S →* (Tb.S ⧸ Ideal.span {((p : ℕ) : Tb.S)})) (ut i))
    (fun i => ⟨Fin.cast hc.symm (Fin.castAdd c i), by
      show (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Tb.S)})) (ws (Fin.cast hc.symm (Fin.castAdd c i))) = _
      rw [hwsu i]; rfl⟩) hGen
  have hCH : KaehlerBasisToricChart.IsKaehlerDifferentialBasisModP p Tb.T.χ ws := isKaehlerDifferentialBasisModP_of_span_quotient Tb.T.toToricFPair ws _ hθ _ hxj hCR
  obtain ⟨T', hχ', hy'⟩ := KaehlerBasisToricChart.exists_toricFPair_parameters_eq_of_basis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFormallySmoothNoetherian Tb.T.toToricFPair ws hCH
  let T1 : ToricChart p (Q.map pb) Tb.c Tb.S :=
    { toToricFPair := T', α := Tb.T.α, αint := Tb.T.αint, g := Tb.T.g,
      isAdicComplete_span_p_interiorCharacter := by rw [hχ']; exact Tb.T.isAdicComplete_span_p_interiorCharacter }
  obtain ⟨T2, h2χ, h2α, h2g, h2y⟩ := exists_toricChart_of_numCoordinates_eq hc T1
  have hχ2 : T2.χ = Tb.T.χ := h2χ.trans hχ'
  have hT2FF : T2.definingElement = Tb.T.definingElement := definingElement_eq_of_eq Tb.T T2 hχ2 h2α h2g
  have hy2 : ∀ j, T2.y j = ws (Fin.cast hc.symm j) := fun j => by
    rw [h2y]; show T'.y _ = _; rw [hy']
  obtain ⟨T, hTα, hTχ, hTy, hTFF⟩ := hM p Q pb γ α Tb.S T2 (fun i => (ut i : Tb.S)) (fun i => (ut i).isUnit)
    hQ hα hbij hker (by rw [h2α]; exact Tb.hα) (fun i => by rw [hy2, hwsu])
  have hTχ' : ∀ q : Q, T.χ (Multiplicative.ofAdd q) =
      Tb.T.χ (Multiplicative.ofAdd ⟨pb q, hmemQb q q.2⟩) * ((∏ i, ut i ^ γ q i : Tb.Sˣ) : Tb.S) := by
    intro q
    rw [hTχ q, hχ2, Units.coe_prod]
    simp only [IsUnit.unit_of_val_units]
  have hιT : ∀ q : Q, Tb.O.ι ⟨unitMonomial e q, hQA q q.2⟩ = Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q)) := by
    intro q; rw [hιq q q.2, hTχ' q]
  have hTα' : (⟨pb (T.α : Fin r → ℤ), hmemQb _ T.α.2⟩ : Q.map pb) = Tb.T.α :=
    Subtype.ext (by show pb (T.α : Fin r → ℤ) = _; rw [hTα]; exact Tb.hα.symm)
  have hv : T.interiorCharacter = Tb.T.interiorCharacter * ((∏ i, ut i ^ γ α i : Tb.Sˣ) : Tb.S) := by
    unfold ToricChart.interiorCharacter
    rw [hTχ' T.α, hTα', hTα]
  obtain ⟨O2, hO2⟩ := exists_toricFChartOf_of_definingElement_eq Tb.T T _ _ Tb.O (hTFF.trans hT2FF).symm _ hv hIeq (fun q => ⟨_, hιT q⟩)
  have hecT : ∀ q : Q, O2.ι ⟨unitMonomial e q, hQA q q.2⟩ = Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q)) := by
    intro q; rw [hO2, hιT q]; rfl
  have heyT : ∀ i, O2.ι ⟨y i, hyA i⟩ = Ideal.Quotient.mk _ (T.y i) := by
    intro i; rw [hO2, ← hyt i, Ideal.quotEquivOfEq_mk, hTy i, hy2, hwsy]
  exact ⟨SubalgebraToricChart.mk hQ hα Tb.noeth c y hyA hQA Tb.S T hTα O2 hecT heyT, fun i => ⟨i, rfl⟩⟩

end RecentredToricChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
