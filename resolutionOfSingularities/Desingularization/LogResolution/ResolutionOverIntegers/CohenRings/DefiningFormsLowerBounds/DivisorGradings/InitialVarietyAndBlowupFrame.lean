import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.InitialVariety
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith pullbackAlong projectiveChart)
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem piece_zero_eq_top (G : TorusGrading Λ K 0) : G.pc 0 = ⊤ := by
  have hsup : (⨆ l, G.pc l) = G.pc 0 := by
    apply le_antisymm
    · exact iSup_le fun l => le_of_eq (congrArg G.pc (Subsingleton.elim l 0))
    · exact le_iSup G.pc 0
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  rw [hsup] at ha hb
  have hi := G.inv 0 b hb
  have hm := G.mul 0 (-0) a b⁻¹ ha hi
  simp only [neg_zero, add_zero] at hm
  rwa [div_eq_mul_inv]

theorem le_of_mem_spec {A R : Subalgebra Λ K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {j : ℕ}

theorem mem_and_one_mem_pullback_of_le (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) {F : EquivariantBoundaryVariety Λ K j} {W V : PointSpace Λ K} (hW : F.IsBlowupModel W)
    (hV : IsOpenSubspace V W) {R R' : Subalgebra Λ K} (hR : R ∈ V) (hR' : R' ∈ F.X) (h1 : (1 : K) ∈ F.π R') (hle : R ≤ R') :
    R' ∈ V ∧ (1 : K) ∈ pullback F.X F.π R' := by
  obtain ⟨hWv, -, -, -, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN).var hW
  obtain ⟨hR'W, h1'⟩ := (hiff R').2 ⟨hR', h1⟩
  obtain ⟨A, -, hRA, hAV⟩ := hV.2 R hR
  exact ⟨hAV ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB).chart_mem hWv (hAV.trans hV.1) hR'W ((le_of_mem_spec hRA).trans hle)), h1'⟩

theorem one_mem_boundaryIdeal_of_le (hB : FrobeniusLiftBase Λ p κ red s t φ) {F : EquivariantBoundaryVariety Λ K j} {R R' : Subalgebra Λ K} (hR : R ∈ F.X) (hR' : R' ∈ F.X)
    (hle : R ≤ R') (h1 : (1 : K) ∈ F.π R) : (1 : K) ∈ F.π R' := by
  rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB).gen F.var F.idl hR hR' hle]
  exact Submodule.subset_span h1

theorem pullback_pullback_of_isOpenSubspace (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) {F : EquivariantBoundaryVariety Λ K j} {W V : PointSpace Λ K} (hW : F.IsBlowupModel W)
    (hV : IsOpenSubspace V W) (hne : V.Nonempty) {R : Subalgebra Λ K} (hR : R ∈ V) :
    pullback V (pullback F.X F.π) R = pullback F.X F.π R := by
  obtain ⟨hWv, -, -, hQ, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN).var hW
  have hVv : IsNormalVariety V := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB).openVar K V W hWv hV hne
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB).pull_self hVv (fun A hA hAV => hQ.1 A hA (hAV.trans hV.1)) hR

theorem pullback_eq_pullbackAlong_id (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) {F : EquivariantBoundaryVariety Λ K j} {W V : PointSpace Λ K}
    (hW : F.IsBlowupModel W) (hV : IsOpenSubspace V W) {R : Subalgebra Λ K} (hR : R ∈ V) :
    pullback F.X F.π R = pullbackAlong F.X ⊤ (⊤ : Subalgebra Λ K).val F.π R := by
  obtain ⟨hWv, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN).var hW
  have hloc : IsLocalSubalgebra R := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.isLocalSubalgebra_of_mem hWv (hV.1 hR)
  unfold pullback pullbackAlong
  congr 1
  ext z
  constructor
  · rintro ⟨R0, hR0, hdom, hz⟩
    exact ⟨⟨z, trivial⟩, R0, hR0, le_top, hz, fun y hy => hdom.1 hy, rfl⟩
  · rintro ⟨x, RY, hRY, -, hx, hsub, rfl⟩
    have hle : RY ≤ R := fun y hy => hsub ⟨y, trivial⟩ hy
    obtain ⟨RY1, ⟨hs, hdom⟩, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB).centre hloc hle
    obtain ⟨hRY1, hle1⟩ := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB).gen F.var hRY).1 hs
    refine ⟨RY1, hRY1, hdom, ?_⟩
    rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB).gen F.var F.idl hRY hRY1 hle1]
    exact Submodule.subset_span hx

end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]

theorem trdeg_eq_of_isOpenInProjectiveSpaceWith {KY : Type u} [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
    {FY : EquivariantBoundaryVariety Λ KY 0} {N : ℕ} {s : Fin (N + 1) → KY} (h : IsOpenInProjectiveSpaceWith FY N s) : Algebra.trdeg Λ KY = N := by
  obtain ⟨hs, -, hind, hfr⟩ := h
  set y : Fin N → KY := fun i => s i.succ / s 0 with hy
  have hmem : ∀ a : Fin (N + 1), s a / s 0 ∈ Algebra.adjoin Λ (Set.range y) := by
    intro a
    refine Fin.cases ?_ (fun i => Algebra.subset_adjoin ⟨i, rfl⟩) a
    rw [div_self (hs 0)]; exact Subalgebra.one_mem _
  have hle : projectiveChart (k := Λ) s 0 ≤ Algebra.adjoin Λ (Set.range y) :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact hmem a)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin Λ (Set.range y)) KY := by
    refine ⟨fun z => ?_⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr z
    have hab : b * (a / b) = a := by field_simp
    refine ⟨Polynomial.C (⟨b, hle hb⟩ : Algebra.adjoin Λ (Set.range y)) * Polynomial.X -
      Polynomial.C ⟨a, hle ha⟩, ?_, ?_⟩
    · intro h0
      have := congrArg (fun q => Polynomial.coeff q 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        Polynomial.coeff_zero] at this
      simp at this
      exact hb0 (congrArg Subtype.val this)
    · simp [Polynomial.aeval_def, hab]
  have htb : IsTranscendenceBasis Λ y := hind.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have := htb.lift_cardinalMk_eq_trdeg
  simpa using this.symm

end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_equivariantBoundaryVariety_restrict (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) :
    ∃ F' : EquivariantBoundaryVariety Λ S.KY 0, F'.X = S.σY.V ∧ F'.G = S.FY.G ∧ F'.π = pullback S.FY.X S.FY.π ∧ F'.p = S.FY.p :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.frameOfHomogeneousOpen Λ hB hFN S.KY 0 S.FY S.σY.W S.σY.V S.σY.model S.σY.op S.σY.ne S.σY.inv

noncomputable def initialVariety (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) : EquivariantBoundaryVariety Λ S.KY 0 :=
  Classical.choose (exists_equivariantBoundaryVariety_restrict hB hFN S)

theorem initialVariety_space (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) : (initialVariety hB hFN S).X = S.σY.V :=
  (Classical.choose_spec (exists_equivariantBoundaryVariety_restrict hB hFN S)).1
theorem initialVariety_grading (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) : (initialVariety hB hFN S).G = S.FY.G :=
  (Classical.choose_spec (exists_equivariantBoundaryVariety_restrict hB hFN S)).2.1
theorem initialVariety_boundaryIdeal (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) :
    (initialVariety hB hFN S).π = pullback S.FY.X S.FY.π := (Classical.choose_spec (exists_equivariantBoundaryVariety_restrict hB hFN S)).2.2.1
theorem initialVariety_residueChar (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) : (initialVariety hB hFN S).p = S.FY.p :=
  (Classical.choose_spec (exists_equivariantBoundaryVariety_restrict hB hFN S)).2.2.2

theorem boundaryContainsParameters_initialVariety (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) : BoundaryContainsParameters (initialVariety hB hFN S) t := by
  intro R hR i
  rw [initialVariety_boundaryIdeal hB hFN S]
  have hRV : R ∈ S.σY.V := by rw [← initialVariety_space hB hFN S]; exact hR
  obtain ⟨-, -, hmod, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN).var S.σY.model
  obtain ⟨RY, hRY, hd⟩ := hmod.1 R (S.σY.op.1 hRV)
  exact Submodule.subset_span ⟨RY, hRY, hd, S.ambient_boundaryContainsParameters RY hRY i⟩

@[reducible] noncomputable def initialBlowupFrame (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) :
    BundledBoundaryVariety.{u} Λ p t 0 where
  K := S.KY
  F := initialVariety hB hFN S
  pe := (initialVariety_residueChar hB hFN S).trans S.peY
  boundaryContainsParameters := boundaryContainsParameters_initialVariety hB hFN S

theorem mem_openSubset_of_mem_initialBlowupFrame {hB : FrobeniusLiftBase Λ p κ red s t φ} {hFN : FiniteNormalization Λ} {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t} {R : Subalgebra Λ S.KY}
    (hR : R ∈ (initialBlowupFrame hB hFN S).F.X) : R ∈ S.σY.V := by
  rw [← initialVariety_space hB hFN S]; exact hR

theorem initialBlowupFrame_boundaryIdeal_apply (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (R : Subalgebra Λ S.KY) :
    (initialBlowupFrame hB hFN S).F.π R = pullback S.FY.X S.FY.π R := by
  show (initialVariety hB hFN S).π R = _
  rw [initialVariety_boundaryIdeal hB hFN S]

noncomputable def initialAmbientMap (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) : EquivariantMapToProductAffineSpace S (initialBlowupFrame hB hFN S) where
  η := ⊤
  mem := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB).top S.FY.var
  ρ := (⊤ : Subalgebra Λ S.KY).val
  ker := fun x => ⟨fun h hu => hu.2.1 h, fun h => by_contra fun h0 => h ⟨Algebra.mem_top, h0, Algebra.mem_top⟩⟩
  T := Fin.elim0
  Tne := fun i => i.elim0
  Thom := fun i => i.elim0
  deg0 := fun x => by
    show (x : S.KY) ∈ (initialVariety hB hFN S).G.pc 0
    rw [piece_zero_eq_top]; trivial
  gen := fun z => ⟨z, Algebra.subset_adjoin (Or.inl ⟨⟨z, trivial⟩, rfl⟩), 1, Subalgebra.one_mem _,
    one_ne_zero, (div_one z).symm⟩
  dom := fun R hR => by
    obtain ⟨-, -, hmod, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN).var S.σY.model
    obtain ⟨RY, hRY, hd⟩ := hmod.1 R (S.σY.op.1 (mem_openSubset_of_mem_initialBlowupFrame hR))
    exact ⟨RY, hRY, le_top, fun x hx => ⟨hd.1 hx, fun hn => (hd.2 ⟨hx, hn⟩).2⟩⟩
  imm := fun R hR h1 => by
    obtain ⟨-, -, -, -, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN).var S.σY.model
    have h1 : (1 : S.KY) ∈ pullback S.FY.X S.FY.π R :=
      Eq.mp (congrArg (fun s => (1 : S.KY) ∈ s) (initialBlowupFrame_boundaryIdeal_apply hB hFN S R)) h1
    obtain ⟨hRX, -⟩ := (hiff R).1 ⟨S.σY.op.1 (mem_openSubset_of_mem_initialBlowupFrame hR), h1⟩
    refine ⟨R, hRX, le_top, ?_, ?_⟩
    · refine Algebra.adjoin_le ?_
      rintro z ((⟨x, hx, rfl⟩ | ⟨i, -⟩) | ⟨i, -⟩)
      · exact hx
      · exact i.elim0
      · exact i.elim0
    · intro x hx
      refine ⟨x, Algebra.subset_adjoin (Or.inl (Or.inl ⟨⟨x, trivial⟩, hx, rfl⟩)), 1,
        Subalgebra.one_mem _, ⟨Subalgebra.one_mem _, one_ne_zero, by simp⟩, (div_one x).symm⟩
  πeq := fun R hR => by
    exact (initialBlowupFrame_boundaryIdeal_apply hB hFN S R).trans (pullback_eq_pullbackAlong_id hB hFN S.σY.model S.σY.op (mem_openSubset_of_mem_initialBlowupFrame hR))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.InitialVariety
