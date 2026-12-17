import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.BoundaryPSpanning
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.InitialChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.InitialPowerInvariant
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TranscendentalAdjoin Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

theorem existsInitialState_of_initialPowerInvariant {p : ℕ} [Fact p.Prime] (hB1 : ExistsPBasisAndDenominatorElement.{u} p) (hTh : ThickOfThickAdjoinTranscendental.{u} p) (hC0 : ExistsInitialChart.{u} p)
    (hI0 : InitialPowerInvariant.{u} p) : ExistsInitialState.{u} p := by
  intro Ω _ _ _ w hc κ l T n hκ hl hn hT hth hrs hE A₀ hA₀ ψ hψ hψ0
  obtain ⟨Al, T', hAlfg, hAll, hAlfr, hT'1, hsup, hA₀eq⟩ := hA₀
  obtain ⟨N, τ, hτA, hτB, b₀, hb₀Al, hb₀⟩ := hB1 Ω w κ l T hκ hl hT Al A₀ T' hAlfg hAll hAlfr hsup hA₀eq
  have hlth := hTh Ω w hc κ l T n hκ hl hn hT hth hrs
  have hb₀0 : b₀ ≠ 0 := hb₀.2.1
  obtain ⟨C, hCAl, hCden, hCmono⟩ := hC0 Ω w hc κ l T n hκ hl hlth hn hE Al hAlfg hAll hAlfr b₀ hb₀Al hb₀0
  obtain ⟨M, c, hcAl, hψeq⟩ := exists_eq_sum_mul_pow_of_mem_sup_adjoin Al T' ((hA₀eq ψ).mp hψ)
  let Ψ : ℕ → Ω := fun j => if j < M then ((c j : Ω)) else 0
  have hΨ : ∀ j, Ψ j ∈ adicCompletion w C.ambientSubring := by
    intro j
    by_cases hj : j < M
    · simp only [Ψ, if_pos hj]; exact mem_adicCompletion_of_mem w _ (hCAl _ (hcAl j))
    · simp only [Ψ, if_neg hj]; exact mem_adicCompletion_of_mem w _ (zero_mem _)
  have hψs : ValuationHasSum w (fun j => Ψ j * (T' : Ω) ^ j) (ψ : Ω) := by
    intro ε hε
    refine ⟨M, fun M' hM' => ?_⟩
    have e1 : ∑ j ∈ Finset.range M, Ψ j * (T' : Ω) ^ j = ∑ j ∈ Finset.range M', Ψ j * (T' : Ω) ^ j :=
      Finset.sum_subset (Finset.range_mono hM') fun j _ hj => by
        simp only [Ψ, if_neg (fun h => hj (Finset.mem_range.mpr h)), zero_mul]
    have e2 : ∑ j ∈ Finset.range M, Ψ j * (T' : Ω) ^ j = (ψ : Ω) := by
      rw [hψeq]; push_cast
      exact Finset.sum_congr rfl fun j hj => by simp only [Ψ, if_pos (Finset.mem_range.mp hj)]
    rw [← e1, e2, sub_self, map_zero]; exact hε
  have hT'tr : Transcendental l (T' : Ω) := by
    intro halg
    have hi : IsIntegral l (T' : Ω) := halg.isIntegral
    have hTK : T ∈ (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) := by
      rw [hsup]
      exact (le_sup_right : κ⟮T⟯ ≤ l ⊔ κ⟮T⟯) (IntermediateField.mem_adjoin_simple_self κ T)
    have hTmem : T ∈ IntermediateField.adjoin l {(T' : Ω)} := mem_adjoin_simple_of_mem_sup l (T' : Ω) hTK
    apply hT
    have hAlg := IntermediateField.isAlgebraic_adjoin_simple hi
    have := hAlg.isAlgebraic (⟨T, hTmem⟩ : IntermediateField.adjoin l {(T' : Ω)})
    exact this.algHom (IntermediateField.val _)
  let σ₀ : ThickUniformizationState p w κ ((l ⊔ κ⟮T⟯ : IntermediateField κ Ω) : Set Ω) (n + 1)
      (Desingularization.rationalRank (Desingularization.restrict w (l ⊔ κ⟮T⟯))) (Desingularization.residueTrdeg κ (Desingularization.restrict w (l ⊔ κ⟮T⟯))) (ψ : Ω) :=
    { κ := κ
      ι := RingEquiv.refl κ
      ρ := 0
      hρ := zero_lt_one
      hι := fun a => by simp
      triv := fun a ha => by
        have ha' : a ≠ 0 := fun h => ha (by rw [h]; rfl)
        exact hl.2.1 a ha'
      ffin := hκ
      l := l
      vff := hl
      thick := hlth
      trdeg := by rw [hn]; push_cast; rfl
      inF := fun a ha ε hε => ⟨a, (le_sup_left : l ≤ l ⊔ κ⟮T⟯) ha, by simpa using hε⟩
      rr := hrs.1
      dd := hrs.2
      U := (T' : Ω)
      Uin := fun ε hε => ⟨(T' : Ω), T'.2, by simpa using hε⟩
      dense := fun a ha ε hε => ⟨a, by
        show a ∈ ((l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) : Set Ω)
        rw [hsup]; exact ha, by simpa using hε⟩
      hU := hT'1
      ch := C
      Ψ := Ψ
      hΨ := hΨ
      hψ := hψs
      thickU := by
        show ThickLocalUniformization.IsThick p (Desingularization.restrict w (l ⊔ κ⟮(T' : Ω)⟯))
        rw [hsup]; exact hth
      rrU := by
        show Desingularization.rationalRank (Desingularization.restrict w (l ⊔ κ⟮(T' : Ω)⟯)) = _
        rw [hsup]
      ddU := by
        show Desingularization.residueTrdeg κ (Desingularization.restrict w (l ⊔ κ⟮(T' : Ω)⟯)) = _
        rw [hsup]
      Utr := hT'tr }
  have hAlA₀ : ∀ g ∈ Al, g ∈ A₀ := fun g hg => (hA₀eq g).mpr ((le_sup_left : Al ≤ Al ⊔ _) hg)
  have hT'A₀ : T' ∈ A₀ :=
    (hA₀eq T').mpr ((le_sup_right : Algebra.adjoin κ {T'} ≤ _) (Algebra.subset_adjoin rfl))
  have hRC : ∀ z ∈ C.ambientSubring, z ∈ σ₀.centerSubring := fun z hz =>
    Subring.subset_closure ⟨z, Algebra.mem_sup_left hz, 1, one_mem _, map_one w, (div_one z).symm⟩
  have hParamMemCenter : (T' : Ω) ∈ σ₀.centerSubring :=
    Subring.subset_closure ⟨(T' : Ω), Algebra.mem_sup_right (Algebra.subset_adjoin rfl), 1, one_mem _,
      map_one w, (div_one _).symm⟩
  refine ⟨σ₀, N, τ, hτA, hτB, ?_, ?_, ?_, ?_, b₀, hb₀, hCmono⟩
  · exact hI0 Ω w hc κ l T n hκ hl hn hT hth hlth hrs Al A₀ T' hAlfg hAll hAlfr hT'1 hsup hA₀eq N τ hτA hτB
      b₀ hb₀Al hb₀ σ₀ rfl rfl rfl hCAl hCden hCmono
  · refine baseLeMonomialFractionRing_mono ?_ hCden
    rintro z ⟨g, hg, rfl⟩
    exact ⟨g, hAlA₀ g hg, rfl⟩
  · exact ⟨T', hT'A₀, rfl⟩
  · rintro z ⟨g, hg, rfl⟩
    obtain ⟨M', c', hc', rfl⟩ := exists_eq_sum_mul_pow_of_mem_sup_adjoin Al T' ((hA₀eq g).mp hg)
    apply mem_adicCompletion_of_mem
    show ((∑ j ∈ Finset.range M', c' j * T' ^ j : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) : Ω) ∈ σ₀.centerSubring
    push_cast
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hRC _ (hCAl _ (hc' j))) (Subring.pow_mem _ hParamMemCenter _)

theorem existsInitialState_of_stateRingProperties {p : ℕ} [Fact p.Prime] (hI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p) : ExistsInitialState.{u} p :=
  existsInitialState_of_initialPowerInvariant (existsPBasisAndDenominatorElement p) (thickOfThickAdjoinTranscendental p) (existsInitialChart p) (initialPowerInvariant_of_stateRingProperties hI)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
