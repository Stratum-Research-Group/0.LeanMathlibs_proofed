import Foliation.AllRanks.Global.Stages.NextSystemAssembly

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Polynomial

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Defs

def stageDatumChart (k : Type u) [Field k] [Algebra k E] {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) :
    Subalgebra k E :=
  normE (Algebra.adjoin k (Set.range D.π))

def stageDatumPointed {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) (τ : E →+* E) (B'' : Subalgebra k E)
    (h : ∀ m, τ (D.π m) ∈ B'') (Q'' : Ideal B'') [Q''.IsPrime] : PointedDatum.{u, u} (Localization.AtPrime Q'') :=
  ⟨D.M, D.Δ, n, (algebraMap B'' (Localization.AtPrime Q'')).comp ((τ.comp D.π).codRestrict B'' h)⟩

abbrev localizedDatum {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) (h : D.M)
    (Dh : Fin D.Δ.rank → IntDerivation (Localization.Away h)) : DerivationDatum (Localization.Away h) :=
  D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh

abbrev localizedHom {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) (h : D.M) (hh : D.π h ≠ 0) :
    Localization.Away h →+* E :=
  IsLocalization.Away.lift h (isUnit_iff_ne_zero.mpr hh)

def IsRootChartPiece {A A' : Type u} [CommRing A] [CommRing A'] {n : ℕ} (B : Subalgebra k E) (j : Subalgebra k E → Set E)
    (D : StageDatum E A n) (h : D.M) (hh : D.π h ≠ 0) (Dh : Fin D.Δ.rank → IntDerivation (Localization.Away h))
    (v : List ℚ) (w N : ℕ) (Dn : StageDatum E A' n) (ph t : E) : Prop :=
  ∃ ci : BlowupChartData (Localization.Away h) D.Δ.rank, ph = localizedHom D h hh ci.radicand ∧
    ci.ChartHypotheses (localizedDatum D h Dh) rfl v ∧ ci.denominator = w ∧ ci.exponent = N ∧ ph ≠ 0 ∧
    ∃ (Dt : Fin D.Δ.rank → IntDerivation ci.AdjoinRadicalAway) (D1 : DerivationDatum ci.chartRing) (π1 : ci.chartRing →+* E),
      ci.IsActionExtension (localizedDatum D h Dh) rfl Dt ∧ ci.IsChartDatum (localizedDatum D h Dh) rfl Dt D1 ∧
      (∀ f, π1 (algebraMap (Localization.Away h) ci.chartRing f) = localizedHom D h hh f) ∧
      π1 ci.radicalInChart = t ∧ t ^ (w * N) = ph ∧
      (∃ (ε : ci.chartRing ≃+* Dn.M) (hr : Dn.Δ.rank = D1.rank),
        (∀ i f, Dn.Δ.derivation (Fin.cast hr.symm i) (ε f) = ε (D1.derivation i f)) ∧
        Dn.Δ.ideal = D1.ideal.map (ε : ci.chartRing →+* Dn.M) ∧ ∀ f, Dn.π (ε f) = π1 f) ∧
      ph ∈ j (awayE B (D.π h)) ∧
      stageDatumChart k Dn = rootChart (awayE B (D.π h)) (j (awayE B (D.π h))) ph t

def IsTrivialPiece {A A' : Type u} [CommRing A] [CommRing A'] {n : ℕ} (B : Subalgebra k E) (j : Subalgebra k E → Set E)
    (D : StageDatum E A n) (h : D.M) (hh : D.π h ≠ 0) (Dh : Fin D.Δ.rank → IntDerivation (Localization.Away h))
    (v : List ℚ) (w N : ℕ) (Dn : StageDatum E A' n) (ph t : E) : Prop :=
  ph = 1 ∧ t = 1 ∧
  (∀ P : Ideal (Localization.Away h), P.IsPrime → (localizedDatum D h Dh).ideal ≤ P → InvariantLexLt ((localizedDatum D h Dh).invariantAt P) v) ∧
  ∃ (D1 : Fin D.Δ.rank → IntDerivation (RootAdjoinedRing (w * N) (1 : Localization.Away h))) (π1 : RootAdjoinedRing (w * N) (1 : Localization.Away h) →+* E),
    (localizedDatum D h Dh).CompatibleDerivations (algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) (1 : Localization.Away h))) D1 ∧
    (∀ f, π1 (algebraMap (Localization.Away h) _ f) = localizedHom D h hh f) ∧ π1 (adjoinedRoot (w * N) (1 : Localization.Away h)) = 1 ∧
    (∃ (ε : RootAdjoinedRing (w * N) (1 : Localization.Away h) ≃+* Dn.M) (hr : Dn.Δ.rank = D.Δ.rank),
      (∀ i f, Dn.Δ.derivation (Fin.cast hr.symm i) (ε f) = ε (D1 i f)) ∧
      Dn.Δ.ideal = ((localizedDatum D h Dh).ideal.map (algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) (1 : Localization.Away h)))).map
        (ε : RootAdjoinedRing (w * N) (1 : Localization.Away h) →+* Dn.M) ∧
      ∀ f, Dn.π (ε f) = π1 f) ∧
    (1 : E) ∈ j (awayE B (D.π h)) ∧
    stageDatumChart k Dn = rootChart (awayE B (D.π h)) (j (awayE B (D.π h))) 1 1

variable (K : IntermediateField k E)

def IsPieceWith {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ)
    (j : Subalgebra k E → Set E) (a : sys.ι) {A' : Type u} [CommRing A'] (Dn : StageDatum E A' n) (ph t : E) : Prop :=
  ∃ (h : (sys.datum a).M) (hh : (sys.datum a).π h ≠ 0) (Dh : Fin (sys.datum a).Δ.rank → IntDerivation (Localization.Away h)),
    (sys.datum a).Δ.CompatibleDerivations (algebraMap (sys.datum a).M (Localization.Away h)) Dh ∧
    (IsRootChartPiece (sys.chart K a) j (sys.datum a) h hh Dh v w N Dn ph t ∨ IsTrivialPiece (sys.chart K a) j (sys.datum a) h hh Dh v w N Dn ph t)

def IsPiece {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ)
    (j : Subalgebra k E → Set E) (a : sys.ι) {A' : Type u} [CommRing A'] (Dn : StageDatum E A' n) : Prop :=
  ∃ ph t : E, IsPieceWith K sys v w N j a Dn ph t

def ChartIdealIsGluedRees {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (N : ℕ) :
    Prop :=
  ∀ a, ∃ Js : ℚ → Ideal (sys.datum a).M, IsReesFiltration Js ∧
    (∀ P' : Ideal (sys.datum a).M, P'.IsPrime → ¬ ((sys.datum a).Δ.ideal ≤ P' ∧ InvariantLexLt v ((sys.datum a).Δ.invariantAt P')) →
      ((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v → FiltrationEqAt P' Js ((sys.datum a).Δ.terminalReesAt P')) ∧
      (¬ ((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v) → FiltrationTrivialAt P' Js)) ∧
    j (sys.chart K a) = spanIn (sys.chart K a) ((sys.datum a).π '' (Js N : Set (sys.datum a).M))

def ZigzagAtFibrePrime {A A' : Type u} [CommRing A] [CommRing A'] {n : ℕ} (D : StageDatum E A n) (D' : StageDatum E A' n)
    (σ : E ≃ₐ[K] E) (P'' : Ideal (fibreProductNormalization K (stageDatumChart k D) (stageDatumChart k D') σ)) : Prop :=
  ∃ B'' : Subalgebra k E, ∃ Q'' : Ideal B'', ∃ hQ : Q''.IsPrime,
    fibreProductNormalization K (stageDatumChart k D) (stageDatumChart k D') σ ≤ B'' ∧ IsNormalDomE B'' ∧
    idealSet Q'' ∩ (fibreProductNormalization K (stageDatumChart k D) (stageDatumChart k D') σ : Set E) = idealSet P'' ∧
    IsEtaleOverAt (stageDatumChart k D) B'' (idealSet Q'') ∧ IsEtaleOverAt (autImage K σ (stageDatumChart k D')) B'' (idealSet Q'') ∧
    ∃ (h : ∀ m, (RingHom.id E) (D.π m) ∈ B'') (h' : ∀ m, (σ.toAlgHom.toRingHom) (D'.π m) ∈ B''),
      letI := hQ; MoveZigzag (stageDatumPointed D (RingHom.id E) B'' h Q'') (stageDatumPointed D' σ.toAlgHom.toRingHom B'' h' Q'')

end Defs

def ZigzagNextStage (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c →
    ∀ w N : ℕ, 1 ≤ w → 1 ≤ N → HasChartInputCoverOnClass.{u} v w N → e = w * N → ChartIdealIsGluedRees K sys v j N →
    ∀ (a a' : sys.ι) (c1 c1' : CS.ι) (Dn : StageDatum E (CS.admissibleCover c1) n) (Dn' : StageDatum E (CS.admissibleCover c1') n),
      sys.pair a = c1 → sys.pair a' = c1' →
      IsPiece K sys v w N j a Dn → IsPiece K sys v w N j a' Dn' →
      (letI := algebraOfLe (P.base_le c1); Dn.IsStage (P.polyAction c1) (P.logIdeal c1) (P.generators c1) (CS.chart c1).val.toRingHom) →
      (letI := algebraOfLe (P.base_le c1'); Dn'.IsStage (P.polyAction c1') (P.logIdeal c1') (P.generators c1') (CS.chart c1').val.toRingHom) →
      ∀ (σ : E ≃ₐ[K] E) (P'' : Ideal (fibreProductNormalization K (stageDatumChart k Dn) (stageDatumChart k Dn') σ)), P''.IsPrime →
        ZigzagAtFibrePrime K Dn Dn' σ P''

end Foliation.AllRanks.Global.Stages

end
