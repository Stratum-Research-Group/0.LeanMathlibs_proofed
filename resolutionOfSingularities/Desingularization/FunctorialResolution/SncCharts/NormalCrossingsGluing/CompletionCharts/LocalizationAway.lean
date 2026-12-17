import Desingularization.FunctorialResolution.FormalTubes.ChartGenerators
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.BaseChangeAlgebras
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.RingEquivalences
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.LocalizationAway
universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.isSimpleNormalCrossing_localizationAway_of_atPrime {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (u : R) [IsLocalization.Away u A]
    (P : Ideal A) [P.IsPrime] (Q1 : Ideal R) [Q1.IsPrime] (h1 : P.comap (algebraMap R A) = Q1) (x : R)
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q1) (Ideal.span {(algebraMap R (Localization.AtPrime Q1) x)}) Fin.elim0) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime P) (Ideal.span {(algebraMap A (Localization.AtPrime P) (algebraMap R A x))})
      Fin.elim0 := by
  subst h1
  have e1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers u)
    (Localization.AtPrime P) P
  let E := IsLocalization.algEquiv (P.comap (algebraMap R A)).primeCompl
    (Localization.AtPrime (P.comap (algebraMap R A))) (Localization.AtPrime P)
  refine _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv E.toRingEquiv _ _ ?_ h
  exact (E.commutes x).trans (IsScalarTower.algebraMap_apply R A (Localization.AtPrime P) x)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.isSimpleNormalCrossing_of_common_localizationAway {R1 R2 A : Type u} [CommRing R1] [CommRing R2] [CommRing A] [Algebra R1 A]
    [Algebra R2 A] (u : R1) (v : R2) [IsLocalization.Away u A] [IsLocalization.Away v A] (P : Ideal A)
    [P.IsPrime] (Q1 : Ideal R1) (Q2 : Ideal R2) [Q1.IsPrime] [Q2.IsPrime]
    (h1 : P.comap (algebraMap R1 A) = Q1) (h2 : P.comap (algebraMap R2 A) = Q2) (x1 : R1) (x2 : R2)
    (hx : algebraMap R1 A x1 = algebraMap R2 A x2)
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q1) (Ideal.span {(algebraMap R1 (Localization.AtPrime Q1) x1)}) Fin.elim0) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q2) (Ideal.span {(algebraMap R2 (Localization.AtPrime Q2) x2)}) Fin.elim0 := by
  subst h1 h2
  have e1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers u)
    (Localization.AtPrime P) P
  have e2 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers v)
    (Localization.AtPrime P) P
  let E1 := IsLocalization.algEquiv (P.comap (algebraMap R1 A)).primeCompl
    (Localization.AtPrime (P.comap (algebraMap R1 A))) (Localization.AtPrime P)
  let E2 := IsLocalization.algEquiv (P.comap (algebraMap R2 A)).primeCompl
    (Localization.AtPrime (P.comap (algebraMap R2 A))) (Localization.AtPrime P)
  refine _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv (E1.toRingEquiv.trans E2.symm.toRingEquiv) _ _ ?_ h
  show E2.symm (E1 (algebraMap R1 _ x1)) = _
  rw [E1.commutes, IsScalarTower.algebraMap_apply R1 A (Localization.AtPrime P), hx,
    ← IsScalarTower.algebraMap_apply R2 A (Localization.AtPrime P), E2.symm.commutes]

section
variable {S : Type u} [CommRing S]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.exists_prime_blowupChart_transfer (J : Ideal S) {j g : S} (hj : j ∈ J) (hg : g ∈ J) (Q : Ideal (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j))
    [Q.IsPrime] (hQ : (⟨_, _root_.Desingularization.FunctorialResolution.FormalTubes.generator_mem_blowupChart J hg⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) ∉ Q) (t : S) :
    ∃ (Q2 : Ideal (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J g)) (_ : Q2.IsPrime),
      (∀ s : S, algebraMap S _ s ∈ Q → algebraMap S _ s ∈ Q2) ∧
      (_root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q2) (Ideal.span {(algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J g) (Localization.AtPrime Q2)
          (algebraMap S _ t))}) Fin.elim0 →
        _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q) (Ideal.span {(algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (Localization.AtPrime Q)
          (algebraMap S _ t))}) Fin.elim0) := by
  let W := Localization.Away (algebraMap S (Localization.Away j) g)
  have hgu : IsUnit (algebraMap S W g) := by
    rw [IsScalarTower.algebraMap_apply S (Localization.Away j) W]
    exact IsLocalization.Away.algebraMap_isUnit _
  letI : Algebra (Localization.Away g) W := (IsLocalization.Away.lift g hgu).toAlgebra
  haveI : IsScalarTower S (Localization.Away g) W := IsScalarTower.of_algebraMap_eq (fun x =>
    (IsLocalization.Away.lift_eq g hgu x).symm)
  haveI : IsLocalization.Away (algebraMap S (Localization.Away g) j) W :=
    IsLocalization.Away.commutes (Localization.Away g) (Localization.Away j) W g j
  let A := (_root_.Desingularization.FunctorialResolution.FormalTubes.chartToTarget J j W).range ⊔ (_root_.Desingularization.FunctorialResolution.FormalTubes.chartToTarget J g W).range
  letI i1 : Algebra (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) A :=
    ((_root_.Desingularization.FunctorialResolution.FormalTubes.chartToTarget J j W).codRestrict A (fun x => le_sup_left (a := (_root_.Desingularization.FunctorialResolution.FormalTubes.chartToTarget J j W).range) ⟨x, rfl⟩)).toRingHom.toAlgebra
  letI i2 : Algebra (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J g) A :=
    ((_root_.Desingularization.FunctorialResolution.FormalTubes.chartToTarget J g W).codRestrict A (fun x => le_sup_right (a := (_root_.Desingularization.FunctorialResolution.FormalTubes.chartToTarget J j W).range) ⟨x, rfl⟩)).toRingHom.toAlgebra
  have l1 := _root_.Desingularization.FunctorialResolution.FormalTubes.isLocalization_side J j g W hj hg A le_sup_left le_sup_right le_rfl
  have l2 := _root_.Desingularization.FunctorialResolution.FormalTubes.isLocalization_side J g j W hg hj A le_sup_right le_sup_left (le_of_eq (sup_comm _ _))
  have disj : Disjoint (Submonoid.powers (⟨_, _root_.Desingularization.FunctorialResolution.FormalTubes.generator_mem_blowupChart J hg⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) : Set (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j)) Q :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hQ
  let P := Q.map (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) A)
  haveI hP : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ A Q ‹_› disj
  have hPQ : P.comap (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) A) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint _ A ‹_› disj
  have hS : ∀ s : S, algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J g) A (algebraMap S _ s) =
      algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) A (algebraMap S _ s) := fun s => by
    apply Subtype.ext
    change _root_.Desingularization.FunctorialResolution.FormalTubes.chartToTarget J g W _ = _root_.Desingularization.FunctorialResolution.FormalTubes.chartToTarget J j W _
    rw [AlgHom.commutes, AlgHom.commutes]
  refine ⟨P.comap (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J g) A), inferInstance, fun s hs => ?_, fun h => ?_⟩
  · rw [Ideal.mem_comap, hS]; exact Ideal.mem_map_of_mem _ hs
  · exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.isSimpleNormalCrossing_of_common_localizationAway (⟨_, _root_.Desingularization.FunctorialResolution.FormalTubes.generator_mem_blowupChart J hj⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J g) (⟨_, _root_.Desingularization.FunctorialResolution.FormalTubes.generator_mem_blowupChart J hg⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j)
      P _ Q rfl hPQ _ _ (hS t) h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.hasNormalCrossingsOnBlowup_of_span (J : Ideal S) (t : S) (G : Set S) (hG : Ideal.span G = J)
    (h : ∀ g ∈ G, ∀ Q : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J g), algebraMap S _ t ∈ Q.asIdeal →
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q.asIdeal) (Ideal.span {(algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J g)
        (Localization.AtPrime Q.asIdeal) (algebraMap S _ t))}) Fin.elim0) : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup J t := by
  intro j hj Q htQ
  have hGJ : ∀ x ∈ Ideal.span G, x ∈ J := fun x hx => hG ▸ hx
  obtain ⟨g, hgG, hgQ⟩ : ∃ g, ∃ hgG : g ∈ G,
      (⟨_, _root_.Desingularization.FunctorialResolution.FormalTubes.generator_mem_blowupChart J (hGJ g (Ideal.subset_span hgG))⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) ∉ Q.asIdeal := by
    by_contra hcon
    push Not at hcon
    have key : ∀ a (ha : a ∈ Ideal.span G),
        (⟨_, _root_.Desingularization.FunctorialResolution.FormalTubes.generator_mem_blowupChart J (hGJ a ha)⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) ∈ Q.asIdeal := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem x hx => exact hcon x hx
      | zero => convert Q.asIdeal.zero_mem; simp
      | add x y hx hy ihx ihy =>
        convert Q.asIdeal.add_mem ihx ihy; simp [add_mul]
      | smul r x hx ihx =>
        convert Q.asIdeal.mul_mem_left (algebraMap S (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) r) ihx
        simp [mul_assoc]
    have h1 := key j (hG ▸ hj)
    apply Q.2.ne_top
    rw [Ideal.eq_top_iff_one]
    convert h1; simp [IsLocalization.Away.mul_invSelf]
  obtain ⟨Q2, hQ2, hs, H⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.exists_prime_blowupChart_transfer J hj (hGJ g (Ideal.subset_span hgG)) Q.asIdeal hgQ t
  exact H (h g hgG ⟨Q2, hQ2⟩ (hs t htQ))

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.hasNormalCrossingsOnBlowup_localizationAway {B : Type u} [CommRing B] (s : B) (B' : Type u) [CommRing B'] [Algebra B B']
    [IsLocalization.Away s B'] (J : Ideal B) (T : B) (h : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup J T) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup (J.map (algebraMap B B')) (algebraMap B B' T) := by
  refine _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.hasNormalCrossingsOnBlowup_of_span _ _ (algebraMap B B' '' J) rfl ?_
  rintro _ ⟨j, hj, rfl⟩ Q hTQ
  let _ := _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.awayAlgebraOfBaseChange j B'
  have _ := _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.isScalarTower_away_baseChange j B'
  let _ := _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.blowupChartAlgebraOfBaseChange J j B'
  have _ := _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.isLocalization_blowupChart_away J j s B'
  set P := Q.asIdeal.comap (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap B B')) (algebraMap B B' j)))
  haveI hP : P.IsPrime := Ideal.comap_isPrime _ _
  have e : algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap B B')) (algebraMap B B' j))
      (algebraMap B (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) T) = algebraMap B' _ (algebraMap B B' T) := by
    apply Subtype.ext
    rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.blowupChartAlgebra_val, _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.chartInclusion_algebraMap, Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]
  have hPt : algebraMap B (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) T ∈ P := by
    show _ ∈ Q.asIdeal
    rw [e]; exact hTQ
  have H := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.isSimpleNormalCrossing_localizationAway_of_atPrime (algebraMap B (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) s) Q.asIdeal P rfl _ (h j hj ⟨P, hP⟩ hPt)
  rw [e] at H
  exact H

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.LocalizationAway
