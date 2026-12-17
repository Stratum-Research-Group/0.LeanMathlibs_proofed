import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.LocalizationRegularModelOfPExpansion
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem isUnit_iff_ne_zero_and_inv_mem {L : Type*} [Field L] {k : Type*} [CommRing k] [Algebra k L] (R : Subalgebra k L) (x : R) :
    IsUnit x ↔ (x : L) ≠ 0 ∧ (x : L)⁻¹ ∈ R := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 h
    have hy' : (x : L) * y = 1 := congrArg Subtype.val hy
    have hx0 : (x : L) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hy'; exact zero_ne_one hy'
    refine ⟨hx0, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right hy']; exact y.2
  · rintro ⟨h0, hi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem eq_one_of_le_one_of_inv_le_one {f : Ω} (h1 : w f ≤ 1) (h2 : w f⁻¹ ≤ 1) (h0 : f ≠ 0) : w f = 1 := by
  refine le_antisymm h1 ?_
  rw [map_inv₀] at h2
  have hpos : 0 < w f := pos_iff_ne_zero.2 (fun h => h0 ((Valuation.zero_iff w).1 h))
  exact (inv_le_one₀ hpos).1 h2

theorem inv_mem_adicCompletion_iff_eq_one (S : Subring Ω) (hw : ∀ y : S, w (y : Ω) ≤ 1) [IsLocalRing (completionSubring w S hw)]
    (hmax : ∀ f : completionSubring w S hw, f ∈ maximalIdeal _ ↔ w (f : Ω) < 1) {f : Ω} (hf : f ∈ adicCompletion w S) :
    (f ≠ 0 ∧ f⁻¹ ∈ adicCompletion w S) ↔ w f = 1 := by
  constructor
  · rintro ⟨h0, hi⟩
    exact eq_one_of_le_one_of_inv_le_one w (valuation_le_one_of_mem_adicCompletion w S hw hf) (valuation_le_one_of_mem_adicCompletion w S hw hi) h0
  · intro h1
    have hne : f ≠ 0 := by rintro rfl; rw [map_zero] at h1; exact zero_ne_one h1
    refine ⟨hne, ?_⟩
    have hu : IsUnit (⟨f, hf⟩ : completionSubring w S hw) := by
      by_contra h
      have := (hmax ⟨f, hf⟩).1 ((mem_maximalIdeal _).2 h)
      change w f < 1 at this
      rw [h1] at this; exact lt_irrefl _ this
    obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 hu
    have hg' : f * (g : Ω) = 1 := congrArg Subtype.val hg
    rw [← eq_inv_of_mul_eq_one_right hg']; exact g.2

theorem essFiniteType_of_eq_div {k L : Type*} [Field k] [Field L] [Algebra k L] (N B : Subalgebra k L) (hB : B.FG) (hBN : B ≤ N)
    (P : L → Prop) (hP1 : P 1) (hPmul : ∀ a b, P a → P b → P (a * b)) (hPinv : ∀ b ∈ B, P b → b ≠ 0 ∧ b⁻¹ ∈ N)
    (hfrac : ∀ z ∈ N, ∃ g ∈ B, ∃ h ∈ B, P h ∧ z = g / h) : Algebra.EssFiniteType k N := by
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Algebra B N := (Subalgebra.inclusion hBN).toRingHom.toAlgebra
  have : IsScalarTower k B N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M : Submonoid B :=
    { carrier := {h | P (h : L)}
      mul_mem' := fun {a b} ha hb => hPmul _ _ ha hb
      one_mem' := hP1 }
  have : IsLocalization M N := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · obtain ⟨h0, hi⟩ := hPinv _ (y : B).2 y.2
      exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
    · obtain ⟨g, hg, h, hh, h1, hz⟩ := hfrac z z.2
      have h0 : h ≠ 0 := (hPinv h hh h1).1
      refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, h1⟩), Subtype.ext ?_⟩
      change (z : L) * h = g
      rw [hz, div_mul_cancel₀ _ h0]
    · have hxy' : x = y := Subtype.ext (by have := congrArg Subtype.val hxy; exact this)
      rw [hxy']
  have : Algebra.EssFiniteType B N := Algebra.EssFiniteType.of_isLocalization N M
  exact Algebra.EssFiniteType.comp k B N

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem localizationIsRegularModelOfPExpansion : LocalizationIsRegularModelOfPExpansion p Ω w := by
  intro κ K hFF hK hth A₀ hfg hfr hle N τ d hτ hpb hA0hat hsp hrk hF A m j u0 W0 hout hκ hr A'' hA''fg hAA''
    hA''S hA''j hA''sp
  obtain ⟨-, hA0A, -, -, -, hAS, hres, hu0A, hW0A, -, hmaxu, hWind, -, hPIndep, -, -, -, -, -⟩ := hout
  obtain ⟨hreg, hcomp, hmax, -, hdim, -, -, hSF⟩ := hF
  have hunit := fun {f : Ω} (hf : f ∈ adicCompletion w d.R.toSubring) => inv_mem_adicCompletion_iff_eq_one w d.R.toSubring (regularLocalChartData_valuation_le_one d) hmax hf
  set F := closureSubfield w (K : Set Ω) with hFdef
  have hKF : ∀ x : K, (x : Ω) ∈ F := fun x => PExpansionSubalgebra.mem_closureSubfield_of_mem w _ x.2
  have hκF : κ ≤ F := fun c hc => hKF (algebraMap κ K ⟨c, hc⟩)
  let _ : Algebra κ F := (Subfield.inclusion hκF).toAlgebra
  let φ : K →ₐ[κ] F :=
    { toFun := fun x => ⟨x, hKF x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hφi : Function.Injective φ := fun a b h =>
    Subtype.ext (show (a : Ω) = b from congrArg (fun z : F => (z : Ω)) h)
  let SF : Subalgebra κ F :=
    { carrier := {f | (f : Ω) ∈ adicCompletion w d.R.toSubring}
      mul_mem' := fun ha hb => mul_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) ha hb
      add_mem' := fun ha hb => add_mem_adicCompletion w _ ha hb
      algebraMap_mem' := fun c => hAS (algebraMap κ K c) (A.algebraMap_mem c) }
  let e : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) ≃+* SF :=
    { toFun := fun f => ⟨⟨f, hSF f.2⟩, f.2⟩
      invFun := fun g => ⟨((g : F) : Ω), g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have : IsRegularLocalRing SF := IsRegularLocalRing.of_ringEquiv e
  have hunitSF : ∀ g : SF, IsUnit g ↔ w ((g : F) : Ω) = 1 := by
    intro g
    rw [isUnit_iff_ne_zero_and_inv_mem SF g, ← hunit g.2]
    constructor
    · rintro ⟨h0, hi⟩
      refine ⟨fun h => h0 (Subtype.ext h), ?_⟩
      have hi' : (((g : F)⁻¹ : F) : Ω) ∈ adicCompletion w d.R.toSubring := hi
      simpa [Subfield.coe_inv] using hi'
    · rintro ⟨h0, hi⟩
      refine ⟨fun h => h0 (by rw [h]; rfl), ?_⟩
      show (((g : F)⁻¹ : F) : Ω) ∈ adicCompletion w d.R.toSubring
      simpa [Subfield.coe_inv] using hi
  have hmaxF : ∀ g : SF, g ∈ maximalIdeal SF ↔ w ((g : F) : Ω) < 1 := by
    intro g
    rw [mem_maximalIdeal, mem_nonunits_iff, hunitSF]
    exact ⟨fun h => lt_of_le_of_ne (valuation_le_one_of_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) g.2) h, fun h => ne_of_lt h⟩
  let tK : Fin (d.r + d.c + d.s) → K := Fin.append u0 W0
  have ht : (fun i => ((tK i : K) : Ω)) = Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω)) :=
    coe_fin_append u0 W0
  have htA : ∀ i, tK i ∈ A := fun i => Fin.addCases (fun i => by simpa [tK] using hu0A i)
    (fun i => by simpa [tK] using hW0A i) i
  rw [← ht] at hPIndep hA''sp
  let uS : Fin (d.r + d.c) → SF := fun i => ⟨φ (u0 i), hAS _ (hu0A i)⟩
  let WS : Fin d.s → SF := fun i => ⟨φ (W0 i), hAS _ (hW0A i)⟩
  have hc : (fun i => ((Fin.append uS WS i : SF) : F)) = fun i => φ (tK i) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [uS, WS, tK]
  have hcoeF : ∀ (a : (Fin (d.r + d.c + d.s) → Fin p) → F),
      ((∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun i => φ (tK i)) I * a I ^ p : F) : Ω) =
        ∑ I, (∏ i, ((tK i : K) : Ω) ^ (I i : ℕ)) * (a I : Ω) ^ p := by
    intro a
    simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
    push_cast
    rfl
  have hφ0 : ∀ h : K, w (h : Ω) = 1 → φ h ≠ 0 := fun h h1 e0 => by
    have : ((φ h : F) : Ω) = 0 := by rw [e0]; rfl
    change (h : Ω) = 0 at this
    rw [this, map_zero] at h1; exact zero_ne_one h1
  let RF : Subalgebra κ F :=
    { carrier := {x | ∃ g ∈ A'', ∃ h ∈ A'', w (h : Ω) = 1 ∧ x = φ g / φ h}
      mul_mem' := by
        rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
        refine ⟨g * g', mul_mem hg hg', h * h', mul_mem hh hh', ?_, ?_⟩
        · rw [IntermediateField.coe_mul, map_mul, h1, h1', one_mul]
        · rw [map_mul, map_mul, div_mul_div_comm]
      add_mem' := by
        rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
        refine ⟨g * h' + h * g', add_mem (mul_mem hg hh') (mul_mem hh hg'), h * h', mul_mem hh hh', ?_, ?_⟩
        · rw [IntermediateField.coe_mul, map_mul, h1, h1', one_mul]
        · rw [div_add_div _ _ (hφ0 h h1) (hφ0 h' h1'), map_add, map_mul, map_mul, map_mul]
      algebraMap_mem' := fun c => ⟨algebraMap κ K c, A''.algebraMap_mem c, 1, one_mem _, by simp,
        by rw [map_one, div_one, AlgHom.commutes]⟩ }
  have hiff : ∀ x : F, x ∈ RF ↔ ∃ a ∈ A''.map φ, ∃ b : SF, (b : F) ∈ A''.map φ ∧ IsUnit b ∧ x = a / b := by
    intro x
    constructor
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      exact ⟨φ g, ⟨g, hg, rfl⟩, ⟨φ h, hA''S h hh⟩, ⟨h, hh, rfl⟩, (hunitSF _).2 h1, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, b, ⟨h, hh, hb⟩, hu, rfl⟩
      have hb' : φ h = (b : F) := hb
      refine ⟨g, hg, h, hh, ?_, by rw [hb']; rfl⟩
      have := (hunitSF b).1 hu
      rw [← hb'] at this; exact this
  obtain ⟨⟨hRreg, hRdim, hRmax, -⟩, h2⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.regularLocalizationOfPBasisSubalgebra p κ F (A''.map φ) SF RF uS WS hFF
    (hA''fg.map φ)
    (by
      rw [hc]
      intro a ha I
      have h0 := congrArg Subtype.val ha
      rw [hcoeF] at h0
      exact Subtype.ext (hPIndep (fun I => (a I : Ω)) (fun I => (a I).2) (h0.trans rfl) I))
    (by
      intro i
      rw [show ((Fin.append uS WS i : SF) : F) = φ (tK i) from congrFun hc i]
      exact ⟨tK i, hAA'' (htA i), rfl⟩)
    (by
      rw [hc]
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨a, haA, hga⟩ := hA''sp g hg
      refine ⟨fun I => φ (a I), fun I => ⟨a I, haA I, rfl⟩, Subtype.ext ?_⟩
      rw [hcoeF]; exact hga)
    (by rintro _ ⟨a, ha, rfl⟩; exact hA''S a ha)
    this
    (by
      ext g
      rw [Ideal.mem_span_range_iff_exists_fun, hmaxF]
      constructor
      · rintro ⟨c, hcg⟩
        refine (hmaxu _ g.2).2 ⟨fun i => ((c i : F) : Ω), fun i => (c i).2, ?_⟩
        rw [← hcg]
        push_cast
        rfl
      · intro h
        obtain ⟨c, hcS, hceq⟩ := (hmaxu _ g.2).1 h
        refine ⟨fun i => ⟨⟨c i, hSF (hcS i)⟩, hcS i⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        push_cast
        rw [hceq]
        rfl)
    (by rw [← ringKrullDim_eq_of_ringEquiv e, hdim]; push_cast; rfl)
    (by
      intro a ha I
      choose b hb using fun I => residue_surjective (R := SF) (a I)
      have h0 : residue SF (∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p WS I * b I ^ p) = 0 := by
        rw [(residue SF).map_finsetSum, ← ha]
        congr 1 with I
        simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_prod, hb]
      have hlt := (hmaxF _).1 ((residue_eq_zero_iff _).1 h0)
      have hlt' : w (∑ I, (∏ i, (W0 i : Ω) ^ (I i : ℕ)) * ((b I : F) : Ω) ^ p) < 1 := by
        convert hlt using 2
        simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, WS]
        rfl
      have := hWind (fun I => ((b I : F) : Ω)) (fun I => (b I).2) hlt' I
      rw [← hb I]
      exact (residue_eq_zero_iff _).2 ((hmaxF _).2 this))
    hiff
  have hdivhat : ∀ a b : K, (a : Ω) ∈ adicCompletion w d.R.toSubring → (b : Ω) ∈ adicCompletion w d.R.toSubring → w (b : Ω) = 1 →
      ((a / b : K) : Ω) ∈ adicCompletion w d.R.toSubring := by
    intro a b ha hb h1
    rw [IntermediateField.coe_div, div_eq_mul_inv]
    exact mul_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) ha ((hunit hb).2 h1).2
  have hsurj : ∀ s : SF, ∃ r : SF, (r : F) ∈ RF ∧ s - r ∈ maximalIdeal SF := by
    intro s
    obtain ⟨a, ha, b, hb, hb1, hlt⟩ := hres _ s.2
    refine ⟨⟨φ (a / b), hdivhat a b (hAS a ha) (hAS b hb) hb1⟩, ⟨a, hAA'' ha, b, hAA'' hb, hb1, map_div₀ φ a b⟩, ?_⟩
    rw [hmaxF]
    convert hlt using 2
  have hcompSF : IsAdicComplete (maximalIdeal SF) SF := by
    have := (IsAdicComplete.congr_ringEquiv (maximalIdeal _) e).2 hcomp
    rwa [map_ringEquiv_maximalIdeal] at this
  have hL : ∀ f : K, (f : Ω) ∈ adicCompletion w d.R.toSubring ↔ ∃ g ∈ A'', ∃ h ∈ A'', w (h : Ω) = 1 ∧ f = g / h := by
    intro f
    constructor
    · intro hf
      have hadj : φ f ∈ IntermediateField.adjoin κ ((A''.map φ : Subalgebra κ F) : Set F) := by
        obtain ⟨a, ha, b, hb, rfl⟩ := hfr f
        rw [map_div₀]
        exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin _ _ ⟨a, hAA'' (hA0A ha), rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨b, hAA'' (hA0A hb), rfl⟩)
      obtain ⟨g, hg, h, hh, h1, he⟩ := (h2 hsurj hcompSF (φ f)).2 ⟨hadj, hf⟩
      exact ⟨g, hg, h, hh, h1, hφi (by rw [he, map_div₀])⟩
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      exact hdivhat g h (hA''S g hg) (hA''S h hh) h1
  set N := MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ with hNdef
  have hKR : ∀ f : K, f ∈ N ↔ φ f ∈ RF := by
    intro f
    show (f : Ω) ∈ adicCompletion w d.R.toSubring ↔ _
    rw [hL f]
    constructor
    · rintro ⟨g, hg, h, hh, h1, rfl⟩; exact ⟨g, hg, h, hh, h1, map_div₀ φ g h⟩
    · rintro ⟨g, hg, h, hh, h1, he⟩; exact ⟨g, hg, h, hh, h1, hφi (by rw [he, map_div₀])⟩
  have hRK : ∀ z ∈ RF, ∃ f : K, f ∈ N ∧ φ f = z := by
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    exact ⟨g / h, hdivhat g h (hA''S g hg) (hA''S h hh) h1, map_div₀ φ g h⟩
  have hu0N : ∀ i, u0 i ∈ N := fun i => hAS _ (hu0A i)
  let yN : Fin d.c → N := fun i => ⟨u0 (Fin.natAdd d.r i), hu0N _⟩
  refine ⟨hL, hu0N, yN, ?_⟩
  let ψ : N ≃ₐ[κ] RF := AlgEquiv.ofBijective ((φ.comp N.val).codRestrict RF (fun x => (hKR x).1 x.2))
    ⟨fun x y hxy => Subtype.ext (hφi (by have := congrArg Subtype.val hxy; exact this)), fun z => by
      obtain ⟨f, hfN, hfz⟩ := hRK z z.2
      exact ⟨⟨f, hfN⟩, Subtype.ext hfz⟩⟩
  have instN : IsRegularLocalRing N := IsRegularLocalRing.of_ringEquiv ψ.symm.toRingEquiv
  have unitN : ∀ x : N, IsUnit x ↔ w ((x : K) : Ω) = 1 := by
    intro x
    rw [isUnit_iff_ne_zero_and_inv_mem N x, ← hunit x.2]
    constructor
    · rintro ⟨h0, hi⟩
      refine ⟨fun h => h0 (Subtype.ext h), ?_⟩
      have hi' : ((((x : K))⁻¹ : K) : Ω) ∈ adicCompletion w d.R.toSubring := hi
      simpa [IntermediateField.coe_inv] using hi'
    · rintro ⟨h0, hi⟩
      refine ⟨fun h => h0 (by rw [h]; rfl), ?_⟩
      show ((((x : K))⁻¹ : K) : Ω) ∈ adicCompletion w d.R.toSubring
      simpa [IntermediateField.coe_inv] using hi
  have ess : Algebra.EssFiniteType κ N :=
    essFiniteType_of_eq_div N A'' hA''fg (fun g hg => hA''S g hg) (fun h => w (h : Ω) = 1) (by simp)
      (fun a b ha hb => by rw [IntermediateField.coe_mul, map_mul, ha, hb, one_mul])
      (fun b hb h1 => by
        have := (hunit (hA''S b hb)).2 h1
        refine ⟨fun h0 => this.1 (by rw [h0]; rfl), ?_⟩
        show (((b⁻¹ : K)) : Ω) ∈ adicCompletion w d.R.toSubring
        rw [IntermediateField.coe_inv]; exact this.2)
      (fun z hz => (hL z).1 hz)
  have frac : IsFractionRing N K := IsFractionRing.of_field (R := N) (K := K) fun z => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hfr z
    exact ⟨⟨a, hA0hat a ha⟩, ⟨b, hA0hat b hb⟩, rfl⟩
  have maxN : ∀ x : N, x ∈ maximalIdeal N ↔ Desingularization.restrict w K x < 1 := by
    intro x
    rw [mem_maximalIdeal, mem_nonunits_iff, unitN]
    show ¬ w ((x : K) : Ω) = 1 ↔ w ((x : K) : Ω) < 1
    exact ⟨fun h => lt_of_le_of_ne (valuation_le_one_of_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) x.2) h, fun h => ne_of_lt h⟩
  let uN : Fin (d.r + d.c) → N := fun i => ⟨u0 i, hu0N i⟩
  have hspanN : Ideal.span (Set.range uN) = maximalIdeal N := by
    ext x
    rw [Ideal.mem_span_range_iff_exists_fun, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero_and_inv_mem N x]
    have hx := hRmax (φ x) ((hKR x).1 x.2)
    have e1 : ¬ ((x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ N) ↔ (φ x = 0 ∨ (φ x)⁻¹ ∉ RF) := by
      rw [← map_inv₀, ← hKR, not_and_or, not_not, map_eq_zero_iff φ hφi]
    rw [e1, hx]
    constructor
    · rintro ⟨c, hcx⟩
      refine ⟨fun i => φ (c i), fun i => (hKR _).1 (c i).2, ?_⟩
      rw [← hcx]
      push_cast
      rw [map_sum]
      simp only [map_mul]
      rfl
    · rintro ⟨c, hcR, hcx⟩
      choose c' hc'N hc'e using fun i => hRK (c i) (hcR i)
      refine ⟨fun i => ⟨c' i, hc'N i⟩, Subtype.ext (hφi ?_)⟩
      rw [hcx]
      push_cast
      rw [map_sum]
      simp only [map_mul, hc'e]
      rfl
  have hrange : Set.range (Fin.append (fun i : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) =>
      (⟨u0 (Fin.castAdd d.c (Fin.cast hr.symm i)), hu0N _⟩ : N)) yN) = Set.range uN := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact ⟨Fin.castAdd d.c (Fin.cast hr.symm i), by simp [uN]⟩
      · exact ⟨Fin.natAdd d.r i, by simp [uN, yN]⟩
    · rintro ⟨j, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · exact ⟨Fin.castAdd d.c (Fin.cast hr i), by simp [uN]⟩
      · exact ⟨Fin.natAdd (Desingularization.rationalRank (Desingularization.restrict w K)) i, by simp [uN, yN]⟩
  refine ⟨instN, ess, frac, fun x => ?_, maxN, by rw [hrange, hspanN], ?_⟩
  · show w ((x : K) : Ω) ≤ 1
    exact valuation_le_one_of_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) x.2
  · rw [ringKrullDim_eq_of_ringEquiv ψ.symm.toRingEquiv.symm, hRdim, hr]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem exists_common_monomial_denominator (S : Subring Ω) (hw : ∀ y : S, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)
    (B : Set Ω) (hB1 : (1 : Ω) ∈ B) (hBmul : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B) {n : ℕ} (f : Fin n → Ω)
    (hf : ∀ i, f i ∈ monomialFractionClosure w B S x) (k : ℕ) :
    ∃ m ∈ B, IsMonomialInCompletion w S x m ∧ ∃ a : Fin n → Ω, (∀ i, a i ∈ B) ∧
      ∀ i, a i / m ∈ adicCompletion w S ∧ (f i - a i / m) / (∏ i, x i) ^ k ∈ adicCompletion w S := by
  choose a ha mi hmi hmono ham hdiff using fun i => (hf i).2 k
  have hprodB : ∀ s : Finset (Fin n), ∏ j ∈ s, mi j ∈ B := fun s =>
    Finset.prod_induction _ (· ∈ B) (fun a b ha hb => hBmul a ha b hb) hB1 (fun j _ => hmi j)
  refine ⟨∏ j, mi j, hprodB _, Finset.prod_induction _ (IsMonomialInCompletion w S x)
    (fun _ _ ha hb => isMonomialInCompletion_mul w S hw x hx0 ha hb) (isMonomialInCompletion_one w S x) (fun i _ => hmono i),
    fun i => a i * ∏ j ∈ Finset.univ.erase i, mi j, fun i => hBmul _ (ha i) _ (hprodB _), fun i => ?_⟩
  have hne : ∏ j ∈ Finset.univ.erase i, mi j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => ne_zero_of_isMonomialInCompletion w S x hx0 (hmono j)
  have he : (a i * ∏ j ∈ Finset.univ.erase i, mi j) / ∏ j, mi j = a i / mi i := by
    rw [← Finset.mul_prod_erase Finset.univ mi (Finset.mem_univ i), mul_div_mul_right _ _ hne]
  beta_reduce
  rw [he]
  exact ⟨ham i, hdiff i⟩

theorem exists_eq_mul_unit_of_sub_div_prod_sq_mem (S : Subring Ω) (hw : ∀ y : S, w (y : Ω) ≤ 1) (hunitS : ∀ y : S, w (y : Ω) = 1 → (y : Ω)⁻¹ ∈ S)
    {r : ℕ} (x : Fin r → Ω) (hxS : ∀ i, x i ∈ S) (hx0 : ∀ i, x i ≠ 0) (i : Fin r) (hxi : w (x i) < 1) (t : Ω)
    (ht : (t - x i) / (∏ j, x j) ^ 2 ∈ adicCompletion w S) :
    ∃ e : Ω, e ∈ adicCompletion w S ∧ e ≠ 0 ∧ e⁻¹ ∈ adicCompletion w S ∧ t = x i * e := by
  have hPS : (∏ j ∈ Finset.univ.erase i, x j) ^ 2 ∈ S := pow_mem (prod_mem fun j _ => hxS j) 2
  let c : S := ⟨x i * (∏ j ∈ Finset.univ.erase i, x j) ^ 2, mul_mem (hxS i) hPS⟩
  have hc : w (c : Ω) < 1 := by
    show w (x i * (∏ j ∈ Finset.univ.erase i, x j) ^ 2) < 1
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (zero_le) hxi (hw ⟨_, hPS⟩)
  obtain ⟨hinv, hne⟩ := inv_one_add_mul_mem_adicCompletion w S hw hunitS ht c hc
  refine ⟨1 + (c : Ω) * ((t - x i) / (∏ j, x j) ^ 2),
    add_mem_adicCompletion w S (mem_adicCompletion_of_mem w S S.one_mem) (mul_mem_adicCompletion w S hw (mem_adicCompletion_of_mem w S c.2) ht), hne, hinv, ?_⟩
  have hP : ∏ j ∈ Finset.univ.erase i, x j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx0 j
  have hxi0 := hx0 i
  show t = x i * (1 + x i * (∏ j ∈ Finset.univ.erase i, x j) ^ 2 * ((t - x i) / (∏ j, x j) ^ 2))
  rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)]
  field_simp
  ring

theorem span_eq_maximalIdeal_of_sub_mem_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} (z u : Fin n → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hclose : ∀ i, u i - z i ∈ maximalIdeal R ^ 2) :
    Ideal.span (Set.range u) = maximalIdeal R := by
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hsq : maximalIdeal R ^ 2 ≤ maximalIdeal R := Ideal.pow_le_self two_ne_zero
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    have := Ideal.add_mem _ (hsq (hclose i)) (hzm i)
    rwa [sub_add_cancel] at this
  · refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) ?_
    have key : ∀ i, z i ∈ Ideal.span (Set.range u) ⊔ maximalIdeal R • maximalIdeal R := by
      intro i
      have h1 : u i ∈ Ideal.span (Set.range u) := Ideal.subset_span ⟨i, rfl⟩
      have h2 : u i - z i ∈ maximalIdeal R • maximalIdeal R := by
        rw [Ideal.smul_eq_mul, ← pow_two]; exact hclose i
      have := Submodule.sub_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
      rwa [sub_sub_cancel] at this
    calc maximalIdeal R = Ideal.span (Set.range z) := hz.symm
      _ ≤ _ := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact key i)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def ApproxOutOfMonomialApproximants : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      CompletionIsRegularInClosure p w K d →
      (∃ b₀ : K, IsPSpanningMultiplier p A₀ τ b₀ ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b₀ : Ω)) →
      ∀ (m : K) (t0 : Fin (d.r + d.c + d.s) → K), m ∈ A₀ →
        IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (m : Ω) →
        (∀ i, ∃ a ∈ A₀, t0 i = a / m) → (∀ i, (t0 i : Ω) ∈ adicCompletion w d.R.toSubring) →
        (∀ i, ((t0 i : Ω) - ((Fin.append (Fin.append d.x d.y) d.W i : d.R) : Ω)) / (∏ i, ((d.x i : d.R) : Ω)) ^ 2 ∈
          adicCompletion w d.R.toSubring) →
      ∃ (A : Subalgebra κ K) (m j : K) (u0 : Fin (d.r + d.c) → K) (W0 : Fin d.s → K), IsApproximatingSubalgebra p Ω w K A₀ d A m j u0 W0

variable {p Ω w}

theorem exists_boundary_eq_mul_unit_of_approx {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) (t0 : Fin (d.r + d.c + d.s) → Ω)
    (ht : ∀ i, (t0 i - ((Fin.append (Fin.append d.x d.y) d.W i : d.R) : Ω)) / (∏ i, ((d.x i : d.R) : Ω)) ^ 2 ∈
      adicCompletion w d.R.toSubring) (i : Fin d.r) :
    ∃ e : Ω, e ∈ adicCompletion w d.R.toSubring ∧ e ≠ 0 ∧ e⁻¹ ∈ adicCompletion w d.R.toSubring ∧
      t0 (Fin.castAdd d.s (Fin.castAdd d.c i)) = ((d.x i : d.R) : Ω) * e := by
  have hxi : w ((d.x i : d.R) : Ω) < 1 := by
    have : IsLocalRing d.R := d.reg.toIsLocalRing
    have hmem : d.x i ∈ IsLocalRing.maximalIdeal d.R := by
      rw [← d.rsp.1]
      exact Ideal.subset_span ⟨Fin.castAdd d.c i, Fin.append_left _ _ _⟩
    exact (d.dom _).2.1 hmem
  have h := ht (Fin.castAdd d.s (Fin.castAdd d.c i))
  simp only [Fin.append_left] at h
  exact exists_eq_mul_unit_of_sub_div_prod_sq_mem w d.R.toSubring (regularLocalChartData_valuation_le_one d) (regularLocalChartData_inv_mem_of_valuation_eq_one d) _ (regularLocalChartData_boundaryCoord_mem d) (regularLocalChartData_boundaryCoord_ne_zero d) i hxi _ h

theorem lt_one_iff_mem_span_approximants {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} {κ' : Subfield Ω} (K : IntermediateField κ' Ω)
    (d : RegularLocalChartData p w κ τ) (hF : CompletionIsRegularInClosure p w K d) (t0 : Fin (d.r + d.c + d.s) → Ω)
    (ht0 : ∀ i, t0 i ∈ adicCompletion w d.R.toSubring)
    (ht : ∀ i, (t0 i - ((Fin.append (Fin.append d.x d.y) d.W i : d.R) : Ω)) / (∏ i, ((d.x i : d.R) : Ω)) ^ 2 ∈
      adicCompletion w d.R.toSubring) :
    ∀ f ∈ adicCompletion w d.R.toSubring, w f < 1 ↔ ∃ c : Fin (d.r + d.c) → Ω, (∀ i, c i ∈ adicCompletion w d.R.toSubring) ∧
      f = ∑ i, c i * t0 (Fin.castAdd d.s i) := by
  obtain ⟨hreg, -, hmax, hspan, -, -, -, -⟩ := hF
  let u : Fin (d.r + d.c) → completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) := fun i => ⟨t0 (Fin.castAdd d.s i), ht0 _⟩
  let μH : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) :=
    ⟨∏ i, ((d.x i : d.R) : Ω), mem_adicCompletion_of_mem w _ (prod_mem fun i _ => regularLocalChartData_boundaryCoord_mem d i)⟩
  have hμ : μH ∈ maximalIdeal _ := (hmax _).2 (regularLocalChartData_valuation_prod_lt_one d)
  have hμ0 : (∏ i, ((d.x i : d.R) : Ω)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => regularLocalChartData_boundaryCoord_ne_zero d i
  have hclose : ∀ i, u i - Fin.append (boundaryCoordInCompletion p w d) (paramInCompletion p w d) i ∈ maximalIdeal _ ^ 2 := by
    intro i
    let gH : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) := ⟨_, ht (Fin.castAdd d.s i)⟩
    have hc : ((Fin.append (boundaryCoordInCompletion p w d) (paramInCompletion p w d) i : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) : Ω) =
        ((Fin.append (Fin.append d.x d.y) d.W (Fin.castAdd d.s i) : d.R) : Ω) := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [boundaryCoordInCompletion, paramInCompletion]
    have : u i - Fin.append (boundaryCoordInCompletion p w d) (paramInCompletion p w d) i = μH ^ 2 * gH := by
      apply Subtype.ext
      show t0 (Fin.castAdd d.s i) - ((Fin.append (boundaryCoordInCompletion p w d) (paramInCompletion p w d) i : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) : Ω) =
        (∏ i, ((d.x i : d.R) : Ω)) ^ 2 * ((t0 (Fin.castAdd d.s i) -
          ((Fin.append (Fin.append d.x d.y) d.W (Fin.castAdd d.s i) : d.R) : Ω)) / (∏ i, ((d.x i : d.R) : Ω)) ^ 2)
      rw [hc, mul_div_cancel₀ _ (pow_ne_zero 2 hμ0)]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hμ 2)
  intro f hf
  have e1 := hmax ⟨f, hf⟩
  rw [← span_eq_maximalIdeal_of_sub_mem_sq _ u hspan hclose, Ideal.mem_span_range_iff_exists_fun] at e1
  change _ ↔ w f < 1 at e1
  rw [← e1]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
    have := congrArg Subtype.val hc
    push_cast at this
    exact this.symm
  · rintro ⟨c, hcH, hfe⟩
    refine ⟨fun i => ⟨c i, hcH i⟩, Subtype.ext ?_⟩
    push_cast
    exact hfe.symm

theorem pIndependent_residues_of_near_residueCoord {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} {κ' : Subfield Ω} (K : IntermediateField κ' Ω)
    (d : RegularLocalChartData p w κ τ) (hF : CompletionIsRegularInClosure p w K d) (W0 : Fin d.s → Ω) (hW0 : ∀ i, W0 i ∈ adicCompletion w d.R.toSubring)
    (hclose : ∀ i, w (W0 i - ((d.W i : d.R) : Ω)) < 1) :
    ∀ a : (Fin d.s → Fin p) → Ω, (∀ I, a I ∈ adicCompletion w d.R.toSubring) →
      w (∑ I, (∏ i, W0 i ^ (I i : ℕ)) * a I ^ p) < 1 → ∀ I, w (a I) < 1 := by
  obtain ⟨hreg, -, hmax, -⟩ := hF
  have : IsLocalRing d.R := d.reg.toIsLocalRing
  intro a ha hlt
  have happrox : ∀ I, ∃ r : d.R, w (a I - (r : Ω)) < 1 := by
    intro I
    obtain ⟨s, -, hs⟩ := ha I
    obtain ⟨N₀, hN⟩ := hs 1 one_pos
    exact ⟨⟨(s N₀ : Ω), (s N₀).2⟩, hN N₀ le_rfl⟩
  choose r hr using happrox
  have hres_eq : ∀ x y : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d), w ((x : Ω) - y) < 1 →
      residue (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) x = residue _ y := by
    intro x y h
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, hmax]
    exact h
  let aH : (Fin d.s → Fin p) → completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) := fun I => ⟨a I, ha I⟩
  let rH : (Fin d.s → Fin p) → completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) := fun I => ⟨(r I : Ω), mem_adicCompletion_of_mem w _ (r I).2⟩
  let W0H : Fin d.s → completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) := fun i => ⟨W0 i, hW0 i⟩
  let WH : Fin d.s → completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) := fun i => ⟨((d.W i : d.R) : Ω), mem_adicCompletion_of_mem w _ (d.W i).2⟩
  have h0 : residue (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) (∑ I, (∏ i, W0H i ^ (I i : ℕ)) * aH I ^ p) = 0 := by
    rw [residue_eq_zero_iff, hmax]
    convert hlt using 2
    push_cast
    rfl
  have h1 : residue (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) (∑ I, (∏ i, W0H i ^ (I i : ℕ)) * aH I ^ p) =
      residue (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) (∑ I, (∏ i, WH i ^ (I i : ℕ)) * rH I ^ p) := by
    simp only [map_sum, map_mul, map_prod, map_pow, hres_eq (W0H _) (WH _) (hclose _), hres_eq (aH _) (rH _) (hr _)]
  rw [h1, residue_eq_zero_iff, hmax] at h0
  let S1 : d.R := ∑ I : Fin d.s → Fin p, (∏ i, d.W i ^ (I i : ℕ)) * r I ^ p
  have hS1 : S1 ∈ maximalIdeal d.R := by
    refine (d.dom S1).2.2 ?_
    convert h0 using 2
    simp only [S1, WH, rH]
    push_cast
    rfl
  rw [← residue_eq_zero_iff] at hS1
  have hz : (0 : ResidueField d.R) = ∑ I : Fin d.s → Fin p, (∏ i, residue d.R (d.W i) ^ (I i : ℕ)) * residue d.R (r I) ^ p := by
    rw [← hS1]; simp [S1, map_prod]
  have hz0 : (0 : ResidueField d.R) = ∑ I : Fin d.s → Fin p, (∏ i, residue d.R (d.W i) ^ (I i : ℕ)) * (0 : ResidueField d.R) ^ p := by
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  have huniq := (d.resP 0).unique hz hz0
  intro I
  have hrI : residue d.R (r I) = 0 := congrFun huniq I
  rw [residue_eq_zero_iff] at hrI
  have hrw : w ((r I : d.R) : Ω) < 1 := (d.dom _).2.1 hrI
  have e : a I = (a I - (r I : Ω)) + (r I : Ω) := by ring
  rw [e]
  exact w.map_add_lt (hr I) hrw

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem aeval_sub_lt_one_of_sub_lt_one (S : Subring Ω) (hw : ∀ y : S, w (y : Ω) ≤ 1) {κ : Subfield Ω} (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w S)
    {M : ℕ} (x y : Fin M → Ω) (hx : ∀ i, x i ∈ adicCompletion w S) (hy : ∀ i, y i ∈ adicCompletion w S) (hxy : ∀ i, w (x i - y i) < 1)
    (P : MvPolynomial (Fin M) κ) :
    MvPolynomial.aeval x P ∈ adicCompletion w S ∧ MvPolynomial.aeval y P ∈ adicCompletion w S ∧
      w (MvPolynomial.aeval x P - MvPolynomial.aeval y P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    refine ⟨hκ c, hκ c, by rw [sub_self, map_zero]; exact zero_lt_one⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨add_mem_adicCompletion w S hP.1 hQ.1, add_mem_adicCompletion w S hP.2.1 hQ.2.1, ?_⟩
    rw [add_sub_add_comm]; exact w.map_add_lt hP.2.2 hQ.2.2
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨mul_mem_adicCompletion w S hw hP.1 (hx i), mul_mem_adicCompletion w S hw hP.2.1 (hy i), ?_⟩
    have e : MvPolynomial.aeval x P * x i - MvPolynomial.aeval y P * y i =
        (MvPolynomial.aeval x P - MvPolynomial.aeval y P) * x i + MvPolynomial.aeval y P * (x i - y i) := by ring
    rw [e]
    refine w.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hP.2.2 (valuation_le_one_of_mem_adicCompletion w S hw (hx i))
    · exact mul_lt_one_of_nonneg_of_lt_one_right (valuation_le_one_of_mem_adicCompletion w S hw hP.2.1) zero_le (hxy i)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def ExistsResidueGenerators : Prop :=
  ∀ (κ : Subfield Ω) {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ), ∃ (M : ℕ) (g : Fin M → d.R),
    ∀ s ∈ adicCompletion w d.R.toSubring, ∃ P Q : MvPolynomial (Fin M) κ,
      w (MvPolynomial.aeval (fun i => ((g i : d.R) : Ω)) Q) = 1 ∧
      w (s - MvPolynomial.aeval (fun i => ((g i : d.R) : Ω)) P / MvPolynomial.aeval (fun i => ((g i : d.R) : Ω)) Q) < 1

def ApproximantsArePBasis : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      CompletionIsRegularInClosure p w K d →
      ∀ t0 : Fin (d.r + d.c + d.s) → K, (∀ i, (t0 i : Ω) ∈ adicCompletion w d.R.toSubring) →
        (∀ i, ((t0 i : Ω) - ((Fin.append (Fin.append d.x d.y) d.W i : d.R) : Ω)) / (∏ i, ((d.x i : d.R) : Ω)) ^ 2 ∈
          adicCompletion w d.R.toSubring) →
        PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (fun i => (t0 i : Ω)) ∧
        PIndependentWithin p (closureSubfield w (K : Set Ω) : Set Ω) (fun i => (t0 i : Ω)) ∧ PBasisAndFrobeniusFiniteness.PSpansWithin p (K : Set Ω) (fun i => (t0 i : Ω))

def ExistsMonomialPPowerDenominator : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      CompletionIsRegularInClosure p w K d →
      (∃ b₀ : K, IsPSpanningMultiplier p A₀ τ b₀ ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b₀ : Ω)) →
      ∀ (A : Subalgebra κ K) (m : K) (t0 : Fin (d.r + d.c + d.s) → K), A.FG → A₀ ≤ A → m ∈ A₀ →
        IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (m : Ω) →
        (∀ f ∈ A, ∃ k : ℕ, ∃ a ∈ A₀, f = a / m ^ k) → (∀ f ∈ A, (f : Ω) ∈ adicCompletion w d.R.toSubring) → (∀ i, t0 i ∈ A) →
        (∀ i, ((t0 i : Ω) - ((Fin.append (Fin.append d.x d.y) d.W i : d.R) : Ω)) / (∏ i, ((d.x i : d.R) : Ω)) ^ 2 ∈
          adicCompletion w d.R.toSubring) →
        PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (fun i => (t0 i : Ω)) →
        PIndependentWithin p (closureSubfield w (K : Set Ω) : Set Ω) (fun i => (t0 i : Ω)) → PBasisAndFrobeniusFiniteness.PSpansWithin p (K : Set Ω) (fun i => (t0 i : Ω)) →
        ∃ j : K, j ∈ A ∧ j ≠ 0 ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (j : Ω) ∧
          ∀ a ∈ A, ∃ b : (Fin (d.r + d.c + d.s) → Fin p) → K, (∀ I, b I ∈ A) ∧
            (j : Ω) ^ p * a = ∑ I, (∏ i, (t0 i : Ω) ^ (I i : ℕ)) * (b I : Ω) ^ p

variable {p Ω w}

theorem existsApproximatingSubalgebra_of_residueGenerators_pBasis (h7 : ExistsResidueGenerators p Ω w) (h13 : ApproximantsArePBasis p Ω w) (h16 : ExistsMonomialPPowerDenominator p Ω w) :
    ExistsApproximatingSubalgebra p Ω w := by
  intro κ K hFF hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hF hb
  obtain ⟨M, g, hg⟩ := h7 κ d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hμ0 : (∏ i, ((d.x i : d.R) : Ω)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
  have hsmall : ∀ z : Ω, z / (∏ i, ((d.x i : d.R) : Ω)) ^ 2 ∈ adicCompletion w d.R.toSubring → w z < 1 := by
    intro z hz
    have e : z = (∏ i, ((d.x i : d.R) : Ω)) ^ 2 * (z / (∏ i, ((d.x i : d.R) : Ω)) ^ 2) := by
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hμ0)]
    rw [e, map_mul, map_pow]
    calc w (∏ i, ((d.x i : d.R) : Ω)) ^ 2 * w _ ≤ w (∏ i, ((d.x i : d.R) : Ω)) ^ 2 * 1 := by
          gcongr; exact valuation_le_one_of_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) hz
      _ < 1 := by rw [mul_one]; exact pow_lt_one₀ zero_le (regularLocalChartData_valuation_prod_lt_one d) two_ne_zero
  let f : Fin (d.r + d.c + d.s + M) → Ω :=
    Fin.append (fun i => ((Fin.append (Fin.append d.x d.y) d.W i : d.R) : Ω)) (fun i => ((g i : d.R) : Ω))
  have hfD : ∀ i, f i ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring
      (fun i => ((d.x i : d.R) : Ω)) := fun i =>
    Fin.addCases (fun i => by simpa [f] using hD _ (Fin.append (Fin.append d.x d.y) d.W i).2)
      (fun i => by simpa [f] using hD _ (g i).2) i
  obtain ⟨m, hmB, hmono, a, haB, hag⟩ := exists_common_monomial_denominator w d.R.toSubring (regularLocalChartData_valuation_le_one d) _ hx0
    ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) (one_mem _) (fun a ha b hb => mul_mem ha hb) f hfD 2
  obtain ⟨m', hm'A, hm'e⟩ := hmB
  have hm'e' : (m' : Ω) = m := hm'e
  subst hm'e'
  choose a' ha'A ha'e using haB
  have hae : ∀ i, (a' i : Ω) = a i := ha'e
  have hm0 : m' ≠ 0 := fun h0 => ne_zero_of_isMonomialInCompletion w _ _ hx0 hmono (by rw [h0]; rfl)
  let t0 : Fin (d.r + d.c + d.s) → K := fun i => a' (Fin.castAdd M i) / m'
  let g0 : Fin M → K := fun i => a' (Fin.natAdd (d.r + d.c + d.s) i) / m'
  have hcoe : ∀ i, ((a' i / m' : K) : Ω) = a i / (m' : Ω) := by
    intro i; rw [IntermediateField.coe_div, hae i]
  have hthat : ∀ i, (t0 i : Ω) ∈ adicCompletion w d.R.toSubring := fun i => by
    show ((a' (Fin.castAdd M i) / m' : K) : Ω) ∈ _
    rw [hcoe]; exact (hag _).1
  have hg0hat : ∀ i, (g0 i : Ω) ∈ adicCompletion w d.R.toSubring := fun i => by
    show ((a' (Fin.natAdd (d.r + d.c + d.s) i) / m' : K) : Ω) ∈ _
    rw [hcoe]; exact (hag _).1
  have htclose : ∀ i, ((t0 i : Ω) - ((Fin.append (Fin.append d.x d.y) d.W i : d.R) : Ω)) /
      (∏ i, ((d.x i : d.R) : Ω)) ^ 2 ∈ adicCompletion w d.R.toSubring := by
    intro i
    have h2 := neg_mem_adicCompletion w _ (hag (Fin.castAdd M i)).2
    simp only [f, Fin.append_left] at h2
    convert h2 using 1
    show (((a' (Fin.castAdd M i) / m' : K) : Ω) - _) / _ = _
    rw [hcoe]
    ring
  have hg0close : ∀ i, w ((g0 i : Ω) - ((g i : d.R) : Ω)) < 1 := by
    intro i
    have h2 := hsmall _ (hag (Fin.natAdd (d.r + d.c + d.s) i)).2
    simp only [f, Fin.append_right] at h2
    rw [Valuation.map_sub_swap] at h2
    show w (((a' (Fin.natAdd (d.r + d.c + d.s) i) / m' : K) : Ω) - _) < 1
    rw [hcoe]; exact h2
  have hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w d.R.toSubring := fun c => hA _ (A₀.algebraMap_mem c)
  let T : Subalgebra κ K :=
    { carrier := {f | ∃ k : ℕ, ∃ a ∈ A₀, f = a / m' ^ k}
      mul_mem' := by
        rintro _ _ ⟨k, a, ha, rfl⟩ ⟨l, b, hb, rfl⟩
        exact ⟨k + l, a * b, mul_mem ha hb, by rw [div_mul_div_comm, pow_add]⟩
      add_mem' := by
        rintro _ _ ⟨k, a, ha, rfl⟩ ⟨l, b, hb, rfl⟩
        refine ⟨k + l, a * m' ^ l + m' ^ k * b, add_mem (mul_mem ha (pow_mem hm'A _)) (mul_mem (pow_mem hm'A _) hb), ?_⟩
        rw [div_add_div _ _ (pow_ne_zero _ hm0) (pow_ne_zero _ hm0), pow_add]
      algebraMap_mem' := fun c => ⟨0, _, A₀.algebraMap_mem c, by rw [pow_zero, div_one]⟩ }
  let S : Subalgebra κ K := Algebra.adjoin κ (Set.range t0 ∪ Set.range g0)
  let A : Subalgebra κ K := A₀ ⊔ S
  have hAfg : A.FG := hfg.sup (Subalgebra.fg_def.2 ⟨_, (Set.finite_range t0).union (Set.finite_range g0), rfl⟩)
  have hAT : ∀ f ∈ A, ∃ k : ℕ, ∃ a ∈ A₀, f = a / m' ^ k := by
    have : A ≤ T := sup_le (fun f hf => ⟨0, f, hf, by rw [pow_zero, div_one]⟩)
      (Algebra.adjoin_le (by
        rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨1, _, ha'A _, by rw [pow_one]⟩
        · exact ⟨1, _, ha'A _, by rw [pow_one]⟩))
    exact fun f hf => this hf
  have hAN : ∀ f ∈ A, (f : Ω) ∈ adicCompletion w d.R.toSubring := by
    have : A ≤ MonomialFractionClosure.intersectCompletion w K d.R.toSubring (regularLocalChartData_valuation_le_one d) hκ := sup_le (fun f hf => hA f hf)
      (Algebra.adjoin_le (by
        rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact hthat i
        · exact hg0hat i))
    exact fun f hf => this hf
  have ht0A : ∀ i, t0 i ∈ A := fun i => (le_sup_right : S ≤ A) (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))
  have hSA : Algebra.adjoin κ (Set.range g0) ≤ A :=
    (Algebra.adjoin_mono Set.subset_union_right).trans le_sup_right
  obtain ⟨h13a, h14, h15⟩ := h13 κ K hFF hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hF t0 hthat htclose
  obtain ⟨j, hjA, hj0, hjmono, hjB1⟩ := h16 κ K hFF hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hF hb A m' t0
    hAfg le_sup_left hm'A hmono hAT hAN ht0A htclose h13a h14 h15
  have hap : Fin.append (fun i => (t0 (Fin.castAdd d.s i) : Ω)) (fun i => (t0 (Fin.natAdd (d.r + d.c) i) : Ω)) =
      fun i => (t0 i : Ω) := Fin.append_castAdd_natAdd (f := fun i => (t0 i : Ω))
  have hcl : ∀ i, w ((t0 (Fin.natAdd (d.r + d.c) i) : Ω) - ((d.W i : d.R) : Ω)) < 1 := by
    intro i
    have h1 := hsmall _ (htclose (Fin.natAdd (d.r + d.c) i))
    simpa only [Fin.append_right] using h1
  have hev : ∀ P : MvPolynomial (Fin M) κ, ((MvPolynomial.aeval g0 P : K) : Ω) =
      MvPolynomial.aeval (fun i => (g0 i : Ω)) P := fun P =>
    MvPolynomial.comp_aeval_apply (f := g0) K.val P
  have h7' : ∀ s ∈ adicCompletion w d.R.toSubring, ∃ a ∈ A, ∃ b ∈ A, w (b : Ω) = 1 ∧ w (s - (a : Ω) / b) < 1 := by
    intro s hs
    obtain ⟨P, Q, hQ1, hlt⟩ := hg s hs
    have hmemA : ∀ P : MvPolynomial (Fin M) κ, MvPolynomial.aeval g0 P ∈ A := fun P =>
      hSA (by rw [← MvPolynomial.aeval_range]; exact ⟨P, rfl⟩)
    have pc := aeval_sub_lt_one_of_sub_lt_one w _ (regularLocalChartData_valuation_le_one d) hκ (fun i => (g0 i : Ω)) (fun i => ((g i : d.R) : Ω)) hg0hat
      (fun i => mem_adicCompletion_of_mem w _ (g i).2) hg0close
    obtain ⟨hP0, hP, hPc⟩ := pc P
    obtain ⟨hQ0, hQ, hQc⟩ := pc Q
    have hValOne : w (MvPolynomial.aeval (fun i => (g0 i : Ω)) Q) = 1 := by
      rw [← hQ1]; apply Valuation.map_eq_of_sub_lt; rw [hQ1]; exact hQc
    refine ⟨_, hmemA P, _, hmemA Q, by rw [hev]; exact hValOne, ?_⟩
    rw [hev, hev]
    set P0 := MvPolynomial.aeval (fun i => (g0 i : Ω)) P
    set Q0 := MvPolynomial.aeval (fun i => (g0 i : Ω)) Q
    set P1 := MvPolynomial.aeval (fun i => ((g i : d.R) : Ω)) P
    set Q1 := MvPolynomial.aeval (fun i => ((g i : d.R) : Ω)) Q
    have hQ0ne : Q0 ≠ 0 := fun h => by rw [h, map_zero] at hValOne; exact zero_ne_one hValOne
    have hQ1ne : Q1 ≠ 0 := fun h => by rw [h, map_zero] at hQ1; exact zero_ne_one hQ1
    have e : s - P0 / Q0 = (s - P1 / Q1) + ((P1 - P0) * Q0 + P0 * (Q0 - Q1)) / (Q1 * Q0) := by
      field_simp; ring
    rw [e]
    refine w.map_add_lt hlt ?_
    rw [map_div₀, map_mul, hQ1, hValOne, mul_one, div_one]
    refine w.map_add_lt ?_ ?_ <;> rw [map_mul]
    · rw [hValOne, mul_one, Valuation.map_sub_swap]; exact hPc
    · exact mul_lt_one_of_nonneg_of_lt_one_right (valuation_le_one_of_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) hP0) zero_le hQc
  refine ⟨A, m', j, fun i => t0 (Fin.castAdd d.s i), fun i => t0 (Fin.natAdd (d.r + d.c) i), hAfg, le_sup_left,
    hm'A, hmono, hAT, hAN, h7', fun i => ht0A _, fun i => ht0A _, exists_boundary_eq_mul_unit_of_approx d (fun i => (t0 i : Ω)) htclose,
    lt_one_iff_mem_span_approximants K d hF (fun i => (t0 i : Ω)) hthat htclose,
    pIndependent_residues_of_near_residueCoord K d hF (fun i => (t0 (Fin.natAdd (d.r + d.c) i) : Ω)) (fun i => hthat _) hcl,
    by rw [hap]; exact h13a, by rw [hap]; exact h14, by rw [hap]; exact h15, hjA, hj0, hjmono, fun a ha => ?_⟩
  obtain ⟨b, hbA, hbe⟩ := hjB1 a ha
  exact ⟨b, hbA, by rw [hap]; exact hbe⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_sum_lt_one {ι : Type*} (s : Finset ι) (h : ι → Ω) (hh : ∀ i ∈ s, w (h i) < 1) : w (∑ i ∈ s, h i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero]; exact zero_lt_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w.map_add_lt (hh a (Finset.mem_insert_self a s)) (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))

theorem exists_aeval_sub_lt_one_of_coeff_approx {κ κ'' : Subfield Ω} (φ : κ'' → κ) (hφ : ∀ b, w ((φ b : Ω) - b) < 1) {M : ℕ} (g : Fin M → Ω)
    (hg : ∀ i, w (g i) ≤ 1) (P'' : MvPolynomial (Fin M) κ'') :
    ∃ P : MvPolynomial (Fin M) κ, w (MvPolynomial.aeval g P - MvPolynomial.aeval g P'') < 1 := by
  refine ⟨∑ v ∈ P''.support, MvPolynomial.monomial v (φ (MvPolynomial.coeff v P'')), ?_⟩
  have hP'' : MvPolynomial.aeval g P'' = ∑ v ∈ P''.support,
      MvPolynomial.aeval g (MvPolynomial.monomial v (MvPolynomial.coeff v P'')) := by
    conv_lhs => rw [MvPolynomial.as_sum P'']
    rw [map_sum]
  rw [hP'', map_sum, ← Finset.sum_sub_distrib]
  refine valuation_sum_lt_one w _ _ fun v _ => ?_
  simp only [MvPolynomial.aeval_monomial, ← sub_mul]
  rw [map_mul]
  have hprod : w (v.prod fun i k => g i ^ k) ≤ 1 := by
    unfold Finsupp.prod
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => zero_le) (fun i _ => by rw [map_pow]; exact pow_le_one₀ zero_le (hg i))
  calc w (algebraMap κ Ω (φ (MvPolynomial.coeff v P'')) - algebraMap κ'' Ω (MvPolynomial.coeff v P'')) *
        w (v.prod fun i k => g i ^ k) ≤ w (algebraMap κ Ω (φ (MvPolynomial.coeff v P'')) -
        algebraMap κ'' Ω (MvPolynomial.coeff v P'')) * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact hφ _

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationApproximation

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem existsResidueGenerators : ExistsResidueGenerators p Ω w := by
  intro κ n τ d
  have : IsLocalRing d.R := d.reg.toIsLocalRing
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff _ _).1 d.eft
  choose φ hφ using d.res.2
  let g : Fin σ.card → d.R := fun i => (σ.equivFin.symm i : d.R)
  refine ⟨σ.card, g, fun s hs => ?_⟩
  have hrange : Algebra.adjoin d.κ'' (σ : Set d.R) = (MvPolynomial.aeval g).range := by
    rw [MvPolynomial.aeval_range]
    congr 1
    ext x
    constructor
    · intro hx; exact ⟨σ.equivFin ⟨x, hx⟩, by simp [g]⟩
    · rintro ⟨i, rfl⟩; exact (σ.equivFin.symm i).2
  have hcoe : ∀ P : MvPolynomial (Fin σ.card) d.κ'', ((MvPolynomial.aeval g P : d.R) : Ω) =
      MvPolynomial.aeval (fun i => ((g i : d.R) : Ω)) P := fun P => MvPolynomial.comp_aeval_apply (f := g) d.R.val P
  obtain ⟨sq, -, hsq⟩ := hs
  obtain ⟨N₀, hN⟩ := hsq 1 one_pos
  let r : d.R := ⟨(sq N₀ : Ω), (sq N₀).2⟩
  have hsr : w (s - (r : Ω)) < 1 := hN N₀ le_rfl
  obtain ⟨t, ht, htu, hrt⟩ := hσ r
  rw [hrange] at ht hrt
  obtain ⟨Q'', rfl⟩ := ht
  obtain ⟨P'', hP''⟩ := hrt
  have ht1 : w ((MvPolynomial.aeval g Q'' : d.R) : Ω) = 1 := by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 htu
    have h1 : ((MvPolynomial.aeval g Q'' : d.R) : Ω) * (v : Ω) = 1 := congrArg Subtype.val hv
    exact eq_one_of_le_one_of_inv_le_one w (d.dom _).1 (by rw [← eq_inv_of_mul_eq_one_right h1]; exact (d.dom v).1)
      (left_ne_zero_of_mul_eq_one h1)
  have hP1 : ((MvPolynomial.aeval g P'' : d.R) : Ω) = (r : Ω) * ((MvPolynomial.aeval g Q'' : d.R) : Ω) := by
    have hP3 : MvPolynomial.aeval g P'' = r * MvPolynomial.aeval g Q'' := hP''
    rw [hP3]; rfl
  have hgle : ∀ i, w ((g i : d.R) : Ω) ≤ 1 := fun i => (d.dom _).1
  have hP1le : w ((MvPolynomial.aeval g P'' : d.R) : Ω) ≤ 1 := (d.dom _).1
  obtain ⟨P, hP⟩ := exists_aeval_sub_lt_one_of_coeff_approx w φ hφ _ hgle P''
  obtain ⟨Q, hQ⟩ := exists_aeval_sub_lt_one_of_coeff_approx w φ hφ _ hgle Q''
  rw [← hcoe] at hP hQ
  refine ⟨P, Q, ?_, ?_⟩ <;>
  generalize hQ1d : ((MvPolynomial.aeval g Q'' : d.R) : Ω) = Q1 at ht1 hP1 hQ <;>
  generalize hP1d : ((MvPolynomial.aeval g P'' : d.R) : Ω) = P1 at hP1 hP hP1le <;>
  generalize MvPolynomial.aeval (fun i => ((g i : d.R) : Ω)) P = P0 at hP ⊢ <;>
  generalize MvPolynomial.aeval (fun i => ((g i : d.R) : Ω)) Q = Q0 at hQ ⊢
  · rw [← ht1]; apply Valuation.map_eq_of_sub_lt; rw [ht1]; exact hQ
  · have hValOne : w Q0 = 1 := by rw [← ht1]; apply Valuation.map_eq_of_sub_lt; rw [ht1]; exact hQ
    have hQ0ne : Q0 ≠ 0 := fun h => by rw [h, map_zero] at hValOne; exact zero_ne_one hValOne
    have hQ1ne : Q1 ≠ 0 := fun h => by rw [h, map_zero] at ht1; exact zero_ne_one ht1
    have hP0 : w P0 ≤ 1 := by
      have e : P0 = (P0 - P1) + P1 := by ring
      rw [e]; exact (w.map_add _ _).trans (max_le hP.le hP1le)
    have hr : (r : Ω) = P1 / Q1 := by rw [hP1, mul_div_cancel_right₀ _ hQ1ne]
    have e : s - P0 / Q0 = (s - (r : Ω)) + ((P1 - P0) * Q0 + P0 * (Q0 - Q1)) / (Q1 * Q0) := by
      rw [hr]; field_simp; ring
    rw [e]
    refine w.map_add_lt hsr ?_
    rw [map_div₀, map_mul, ht1, hValOne, mul_one, div_one]
    refine w.map_add_lt ?_ ?_ <;> rw [map_mul]
    · rw [hValOne, mul_one, Valuation.map_sub_swap]; exact hP
    · exact mul_lt_one_of_nonneg_of_lt_one_right hP0 zero_le hQ

theorem existsApproximatingSubalgebra_of_pBasis_monomialDen (h13 : ApproximantsArePBasis p Ω w) (h16 : ExistsMonomialPPowerDenominator p Ω w) : ExistsApproximatingSubalgebra p Ω w :=
  existsApproximatingSubalgebra_of_residueGenerators_pBasis existsResidueGenerators h13 h16

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
