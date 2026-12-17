import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.Invariant.TayMap
import LargeCharacteristic.Taylor
import LargeCharacteristic.Invariant.GenericityTay
import LargeCharacteristic.Invariant.GenericityLimit
import LargeCharacteristic.Foundations.PBasisCompletion
import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.Invariant.TayAdmissible

noncomputable section

namespace LargeCharacteristic

open scoped ENNReal

variable {p N : ℕ} {R β ι : Type*} [CommRing R]

def invAtPrime (p : ℕ) (b : β → R) (x : Ideal R) [x.IsPrime] (F : MonicSystem R ι) (g : Gauge N) :
    ℝ≥0∞ :=
  ⨅ (B₀ : Set β) (_ : IsPBasis p fun i : B₀ => algebraMap R x.ResidueField (b i))
    (_ : Fintype (B₀ᶜ : Set β)),
    (F.map ((MvPowerSeries.map (algebraMap R x.ResidueField)).comp (taylorMap b B₀ᶜ))).inv g

theorem gen_exists_not_mem [Fact p.Prime] [NeZero N] [Finite ι] [IsNoetherianRing R] [CharP R p]
    {b : β → R} (hb : IsPBasis p b) (Z : Set β) (hZ : Z.Finite) (y : Ideal R) [y.IsPrime]
    (hy : y = Ideal.span (b '' Z))
    (hC : IsPBasis p fun i : (Zᶜ : Set β) => Ideal.Quotient.mk y (b i))
    (F : MonicSystem R ι) (g : Gauge N) (hg : g.Good p) (hinv : invAtPrime p b y F g ≠ ⊤) :
    ∃ a : R, a ∉ y ∧ ∀ (x : Ideal R) (_ : x.IsPrime), y ≤ x →
      ringKrullDim (Localization.AtPrime x) ≤ ((N - 1 : ℕ) : WithBot ℕ∞) →
      invAtPrime p b x F g < invAtPrime p b y F g → a ∈ x := by
  classical
  have hp : p.Prime := Fact.out
  by_contra hcon
  push Not at hcon

  let I : Type _ := {x : PrimeSpectrum R // y ≤ x.asIdeal ∧
    ringKrullDim (Localization.AtPrime x.asIdeal) ≤ ((N - 1 : ℕ) : WithBot ℕ∞) ∧
    invAtPrime p b x.asIdeal F g < invAtPrime p b y F g}

  let S : {a : R // a ∉ y} → Set I := fun a => {x | a.1 ∉ x.1.asIdeal}
  have hS : ∀ a, (S a).Nonempty := by
    intro a
    obtain ⟨x, hxp, hyx, hdim, hlt, hax⟩ := hcon a.1 a.2
    exact ⟨⟨⟨x, hxp⟩, hyx, hdim, hlt⟩, hax⟩
  haveI : Nonempty {a : R // a ∉ y} :=
    ⟨⟨1, fun h => (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one y).mpr h)⟩⟩
  have hdir : Directed (· ≥ ·) fun a => Filter.principal (S a) := by
    intro a a'
    refine ⟨⟨a.1 * a'.1, fun h => ?_⟩, ?_, ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h with h' | h'
      · exact a.2 h'
      · exact a'.2 h'
    · exact Filter.principal_mono.mpr fun x hx h => hx (Ideal.mul_mem_right _ _ h)
    · exact Filter.principal_mono.mpr fun x hx h => hx (Ideal.mul_mem_left _ _ h)
  haveI : (⨅ a, Filter.principal (S a)).NeBot :=
    Filter.iInf_neBot_of_directed' hdir fun a => Filter.principal_neBot_iff.mpr (hS a)
  let U : Ultrafilter I := Ultrafilter.of (⨅ a, Filter.principal (S a))
  have hU : ∀ a : R, a ∉ y → ∀ᶠ x in (U : Filter I), a ∉ x.1.asIdeal := fun a ha =>
    Ultrafilter.of_le _ (Filter.mem_iInf_of_mem ⟨a, ha⟩ (Filter.mem_principal_self _))

  let K : I → Type _ := fun x => x.1.asIdeal.ResidueField
  haveI hKp : ∀ x : I, CharP (K x) p := fun x => PBasis.charP_residueField (p := p) x.1.asIdeal
  have hxB : ∀ x : I, ∃ (B₀ : Set β) (_ : IsPBasis p fun i : B₀ => algebraMap R (K x) (b i))
      (_ : Fintype (B₀ᶜ : Set β)),
      (F.map ((MvPowerSeries.map (algebraMap R (K x))).comp (taylorMap b B₀ᶜ))).inv g <
        invAtPrime p b y F g := by
    intro x
    have h : (⨅ (B₀ : Set β) (_ : IsPBasis p fun i : B₀ => algebraMap R (K x) (b i))
        (_ : Fintype (B₀ᶜ : Set β)),
        (F.map ((MvPowerSeries.map (algebraMap R (K x))).comp (taylorMap b B₀ᶜ))).inv g) <
          invAtPrime p b y F g := x.2.2.2
    obtain ⟨B₀, h⟩ := iInf_lt_iff.mp h
    obtain ⟨hB₀, h⟩ := iInf_lt_iff.mp h
    obtain ⟨hF, h⟩ := iInf_lt_iff.mp h
    exact ⟨B₀, hB₀, hF, h⟩
  choose B hBp hBf hBlt using hxB
  have hZB : ∀ x : I, Z ⊆ (B x)ᶜ := by
    intro x i hi hiB
    have h0 : algebraMap R (K x) (b i) = 0 := by
      apply Ideal.algebraMap_residueField_eq_zero.mpr
      apply x.2.1
      rw [hy]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    exact genericity_ne_zero_of_isPIndependent (hBp x).isPIndependent ⟨i, hiB⟩ h0
  have hcard : ∀ x : I, (B x)ᶜ.ncard ≤ N - 1 := by
    intro x
    have h1 := IsPBasis.ringKrullDim_localization hb x.1.asIdeal (B x) (hBp x)
    have h2 := x.2.2.1
    rw [h1] at h2
    exact_mod_cast h2
  have hfinB : ∀ x : I, ((B x)ᶜ : Set β).Finite := fun x => by
    haveI := hBf x
    exact Set.toFinite _

  let e : I → ℕ := fun x => ((B x)ᶜ \ Z).ncard
  obtain ⟨e₀, -, he₀⟩ := genericity_eventually_eq_of_finite U (f := e) (S := Set.Iic N)
    (Set.finite_Iic N) (Filter.Eventually.of_forall fun x => by
      show ((B x)ᶜ \ Z).ncard ≤ N
      exact (Set.ncard_le_ncard Set.sdiff_subset (hfinB x)).trans
        ((hcard x).trans (Nat.sub_le _ _)))
  have henum : ∀ x : I, e x = e₀ → ∃ f : Fin e₀ → ↥(Zᶜ : Set β), Function.Injective f ∧
      ∀ i : ↥(Zᶜ : Set β), i.1 ∉ B x ↔ i ∈ Set.range f := by
    intro x hx
    let E' : Set ↥(Zᶜ : Set β) := {i | i.1 ∉ B x}
    have himg : Subtype.val '' E' = (B x)ᶜ \ Z := by
      ext i
      constructor
      · rintro ⟨i', hi', rfl⟩
        exact ⟨hi', i'.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨i, h2⟩, h1, rfl⟩
    have hcardE : Nat.card E' = e₀ := by
      rw [Nat.card_coe_set_eq, ← hx]
      show E'.ncard = ((B x)ᶜ \ Z).ncard
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    haveI : Finite E' := by
      haveI := hBf x
      refine Finite.of_injective (fun i : E' => (⟨i.1.1, i.2⟩ : ↥(B x)ᶜ)) fun a a' h => ?_
      apply Subtype.ext
      apply Subtype.ext
      simpa using congrArg Subtype.val h
    let eqv : Fin e₀ ≃ E' := (finCongr hcardE.symm).trans (Finite.equivFin E').symm
    refine ⟨fun j => (eqv j).1, Subtype.val_injective.comp eqv.injective, fun i =>
      ⟨fun hi => ⟨eqv.symm ⟨i, hi⟩, by simp⟩, ?_⟩⟩
    rintro ⟨j, rfl⟩
    exact (eqv j).2
  obtain ⟨x₁, hx₁⟩ := he₀.exists
  obtain ⟨f₁, -⟩ := henum x₁ hx₁
  have henum' : ∀ x : I, ∃ f : Fin e₀ → ↥(Zᶜ : Set β), e x = e₀ → Function.Injective f ∧
      ∀ i : ↥(Zᶜ : Set β), i.1 ∉ B x ↔ i ∈ Set.range f := by
    intro x
    by_cases h : e x = e₀
    · obtain ⟨f, hf⟩ := henum x h
      exact ⟨f, fun _ => hf⟩
    · exact ⟨f₁, fun h' => absurd h' h⟩
  choose ιx hιx using henum'

  let J₁ : Set (Fin e₀) := {j | ∃ i, ∀ᶠ x in (U : Filter I), ιx x j = i}
  have hJ : ∀ j : ↥J₁, ∃ i, ∀ᶠ x in (U : Filter I), ιx x j = i := fun j => j.2
  choose i₁ hi₁ using hJ
  have hi₁inj : Function.Injective i₁ := by
    intro j j' h
    obtain ⟨x, hx1, hx2, hx3⟩ := ((hi₁ j).and ((hi₁ j').and he₀)).exists
    apply Subtype.ext
    exact (hιx x hx3).1 (hx1.trans (h.trans hx2.symm))
  let s : Set ↥(Zᶜ : Set β) := Set.range i₁
  let σ' : Type _ := {j : Fin e₀ // j ∉ J₁}
  let eF : Fin e₀ ≃ ↥s ⊕ σ' := (Equiv.sumCompl (· ∈ J₁)).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective i₁ hi₁inj) (Equiv.refl _))
  have hnots : ∀ i : ↥(Zᶜ : Set β), i ∉ s → ∀ᶠ x in (U : Filter I), i.1 ∈ B x := by
    intro i hi
    have hj : ∀ j : Fin e₀, ∀ᶠ x in (U : Filter I), ιx x j ≠ i := by
      intro j
      by_cases hjJ : j ∈ J₁
      · filter_upwards [hi₁ ⟨j, hjJ⟩] with x hx
        rw [hx]
        exact fun h => hi ⟨⟨j, hjJ⟩, h⟩
      · exact Ultrafilter.eventually_not.mpr fun h => hjJ ⟨i, h⟩
    filter_upwards [Filter.eventually_all.mpr hj, he₀] with x hx hex
    by_contra hiB
    obtain ⟨j, hj⟩ := ((hιx x hex).2 i).mp hiB
    exact hx j hj

  have hζfin : ((Zᶜ : Set β)ᶜ).Finite := by
    rw [compl_compl]
    exact hZ
  letI : Fintype ↥((Zᶜ : Set β)ᶜ) := hζfin.fintype
  have hmemZ : ∀ z : ↥((Zᶜ : Set β)ᶜ), z.1 ∈ Z := fun z => by simpa using z.2
  let fw : ∀ x : I, e x = e₀ → ↥((Zᶜ : Set β)ᶜ) ⊕ (↥s ⊕ σ') → ↥(B x)ᶜ := fun x hx =>
    Sum.elim (fun z => ⟨z.1, hZB x (hmemZ z)⟩)
      (fun w => ⟨(ιx x (eF.symm w)).1, ((hιx x hx).2 _).mpr ⟨_, rfl⟩⟩)
  have hfw : ∀ x (hx : e x = e₀), Function.Bijective (fw x hx) := by
    intro x hx
    constructor
    · rintro (z | w) (z' | w') h <;>
        simp only [fw, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
      · exact congrArg Sum.inl (Subtype.ext h)
      · have h' := hmemZ z
        rw [h] at h'
        exact absurd h' (ιx x (eF.symm w')).2
      · have h' := hmemZ z'
        rw [← h] at h'
        exact absurd h' (ιx x (eF.symm w)).2
      · exact congrArg Sum.inr (eF.symm.injective ((hιx x hx).1 (Subtype.ext h)))
    · rintro ⟨i, hi⟩
      by_cases hiZ : i ∈ Z
      · exact ⟨Sum.inl ⟨i, by simpa using hiZ⟩, rfl⟩
      · obtain ⟨j, hj⟩ := ((hιx x hx).2 ⟨i, hiZ⟩).mp hi
        refine ⟨Sum.inr (eF j), ?_⟩
        simp only [fw, Sum.elim_inr, Equiv.symm_apply_apply, hj]
  let ex : ∀ x (hx : e x = e₀), (↥((Zᶜ : Set β)ᶜ) ⊕ (↥s ⊕ σ')) ≃ ↥(B x)ᶜ := fun x hx =>
    Equiv.ofBijective (fw x hx) (hfw x hx)

  have hTay : ∀ t : Set β, IsTaylorMap b t id (taylorMap b t) := fun t =>
    taylorMap_isTaylorMap (exists_isTaylorMap hb t id)
  let Th : ∀ x : I, R →+* MvPowerSeries (↥((Zᶜ : Set β)ᶜ) ⊕ (↥s ⊕ σ')) (K x) := fun x =>
    if hx : e x = e₀ then
      (MvPowerSeries.renameEquiv (K x) (ex x hx).symm).toRingEquiv.toRingHom.comp
        ((MvPowerSeries.map (algebraMap R (K x))).comp (taylorMap b (B x)ᶜ))
    else MvPowerSeries.C.comp (algebraMap R (K x))
  have hTh0 : ∀ x r, MvPowerSeries.constantCoeff (Th x r) = algebraMap R (K x) r := by
    intro x r
    by_cases hx : e x = e₀
    · simp only [Th, dif_pos hx, RingHom.comp_apply]
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      change MvPowerSeries.coeff 0 (MvPowerSeries.renameEquiv (K x) (ex x hx).symm _) = _
      rw [MonicSystem.scaling_coeff_rename, Finsupp.equivMapDomain_zero,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_map,
        (hTay _).constantCoeff_apply]
    · simp only [Th, dif_neg hx, RingHom.comp_apply, MvPowerSeries.constantCoeff_C]
  have hThB1 : ∀ x (hx : e x = e₀) i (hi : i ∈ (B x)ᶜ), Th x (b i) =
      MvPowerSeries.C (algebraMap R (K x) (b i)) + MvPowerSeries.X ((ex x hx).symm ⟨i, hi⟩) := by
    intro x hx i hi
    simp only [Th, dif_pos hx, RingHom.comp_apply, (hTay _).apply_of_mem i hi, map_add,
      MvPowerSeries.map_C, MvPowerSeries.map_X]
    simp [MvPowerSeries.renameEquiv_apply, MvPowerSeries.rename_C, MvPowerSeries.rename_X]
  have hThB2 : ∀ x (hx : e x = e₀) i (hi : i ∉ (B x)ᶜ), Th x (b i) =
      MvPowerSeries.C (algebraMap R (K x) (b i)) := by
    intro x hx i hi
    simp only [Th, dif_pos hx, RingHom.comp_apply, (hTay _).apply_of_not_mem i hi,
      MvPowerSeries.map_C]
    simp [MvPowerSeries.renameEquiv_apply, MvPowerSeries.rename_C]

  obtain ⟨Φ, hΦ⟩ := ultraproduct_exists_powerSeriesHom (U := U) (K := K)
    (↥((Zᶜ : Set β)ᶜ) ⊕ (↥s ⊕ σ'))
  have hVcard1 : Fintype.card (↥((Zᶜ : Set β)ᶜ) ⊕ (↥s ⊕ σ')) ≤ N - 1 := by
    haveI := hBf x₁
    rw [Fintype.card_congr (ex x₁ hx₁), ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard x₁
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hVcard : Fintype.card (↥((Zᶜ : Set β)ᶜ) ⊕ (↥s ⊕ σ')) ≤ N := hVcard1.trans (Nat.sub_le _ _)
  have hcardTay : Fintype.card (↥((Zᶜ : Set β)ᶜ) ⊕ (↥s ⊕ σ')) + 1 ≤ N := by omega
  have hinvx : ∀ᶠ x in (U : Filter I),
      (F.map (Th x)).inv g < ENNReal.ofReal (invAtPrime p b y F g).toReal := by
    rw [ENNReal.ofReal_toReal hinv]
    filter_upwards [he₀] with x hx
    letI := hBf x
    have h1 : F.map (Th x) =
        (F.map ((MvPowerSeries.map (algebraMap R (K x))).comp (taylorMap b (B x)ᶜ))).map
          (MvPowerSeries.renameEquiv (K x) (ex x hx).symm).toRingEquiv.toRingHom := by
      simp only [Th, dif_pos hx, MonicSystem.map_map]
    rw [h1, MonicSystem.inv_map_ringEquiv _ _ (ex x hx).symm g]
    exact hBlt x
  have hlimit := genericity_inv_ultraproduct_lt U F g hg hVcard Th hΦ _ hinvx

  haveI hCy : CharP y.ResidueField p := PBasis.charP_residueField (p := p) y
  have hPy : IsPBasis p fun i : (Zᶜ : Set β) => algebraMap R y.ResidueField (b i) := by
    haveI : CharP (R ⧸ y) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk y), CharP.cast_eq_zero, map_zero])
    have h1 := hC.isLocalization (nonZeroDivisors (R ⧸ y)) y.ResidueField
    convert h1 using 2 with i
    rw [IsScalarTower.algebraMap_apply R (R ⧸ y) y.ResidueField, Ideal.Quotient.algebraMap_eq]
  let Thy : R →+* MvPowerSeries ↥((Zᶜ : Set β)ᶜ) y.ResidueField :=
    (MvPowerSeries.map (algebraMap R y.ResidueField)).comp (taylorMap b (Zᶜ : Set β)ᶜ)
  have hyle : invAtPrime p b y F g ≤ (F.map Thy).inv g := by
    unfold invAtPrime
    exact iInf_le_of_le (Zᶜ : Set β) (iInf_le_of_le hPy (iInf_le_of_le inferInstance le_rfl))

  let ρ : R →+* Ultraproduct U K :=
    (Ultraproduct.mk U K).comp (RingHom.pi fun x => algebraMap R (K x))
  have hρy : ∀ a ∈ y, ρ a = 0 := by
    intro a ha
    show Ultraproduct.mk U K (fun x => algebraMap R (K x) a) = 0
    rw [show (fun x => algebraMap R (K x) a) = 0 from
      funext fun x => Ideal.algebraMap_residueField_eq_zero.mpr (x.2.1 ha)]
    exact map_zero _
  let ρbar : R ⧸ y →+* Ultraproduct U K := Ideal.Quotient.lift y ρ hρy
  have hρinj : Function.Injective ρbar := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem]
    by_contra ha
    simp only [ρbar, Ideal.Quotient.lift_mk] at hq
    refine genericity_mk_ne_zero U (a := fun x => algebraMap R (K x) a) ?_ hq
    filter_upwards [hU a ha] with x hx
    exact fun h0 => hx (Ideal.algebraMap_residueField_eq_zero.mp h0)
  let j : y.ResidueField →+* Ultraproduct U K := IsFractionRing.lift hρinj
  have hj : ∀ r, j (algebraMap R y.ResidueField r) =
      Ultraproduct.mk U K (fun x => algebraMap R (K x) r) := by
    intro r
    rw [IsScalarTower.algebraMap_apply R (R ⧸ y) y.ResidueField, IsFractionRing.lift_algebraMap,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.lift_mk]
    rfl
  haveI : CharP (Ultraproduct U K) p := charP_of_injective_ringHom j.injective p

  have hind : IsPIndependent p
      (fun i : {i : ↥(Zᶜ : Set β) // i ∉ s} => j (algebraMap R y.ResidueField (b i.1))) := by
    intro a ha h0
    let Fs : Finset {i : ↥(Zᶜ : Set β) // i ∉ s} := a.support.biUnion fun μ => μ.support
    have hae : ∀ᶠ x in (U : Filter I), ∀ t ∈ Fs, t.1.1 ∈ B x :=
      (Filter.eventually_all_finset Fs).mpr fun t _ => hnots t.1 t.2
    have hsub : IsPIndependent p
        (fun t : ↥Fs => Ultraproduct.mk U K (fun x => algebraMap R (K x) (b t.1.1.1))) := by
      apply ultraproduct_isPIndependent (fun t : ↥Fs => fun x => algebraMap R (K x) (b t.1.1.1))
      filter_upwards [hae] with x hx
      exact PBasis.isPIndependent_comp_injective hp.pos (hBp x).isPIndependent
        (f := fun t : ↥Fs => (⟨t.1.1.1, hx t.1 t.2⟩ : B x)) (fun t t' h => by
          simp only [Subtype.mk.injEq] at h
          exact Subtype.ext (Subtype.ext (Subtype.ext h)))
    refine PBasis.eq_zero_of_comp (f := (Subtype.val : ↥Fs → _)) Subtype.val_injective ?_ a ?_
      ha h0
    · convert hsub using 1
      funext t
      simp only [Function.comp_apply, hj]
    · intro μ hμ i hi
      exact ⟨⟨i, Finset.mem_biUnion.mpr ⟨μ, hμ, hi⟩⟩, rfl⟩

  obtain ⟨θ, hθ⟩ := genericity_exists_isTayMap (ζ := ↥((Zᶜ : Set β)ᶜ)) (σ := σ') hPy j s hind
  have hcomp : θ.comp Thy = Φ.comp (RingHom.pi Th) := by
    apply genericity_ringHom_ext hb.isPGenerating
    · intro r
      simp only [RingHom.comp_apply]
      rw [MonicSystem.riTay_constantCoeff_map hθ,
        ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply (Φ _), hΦ]
      simp only [Thy, RingHom.comp_apply, MvPowerSeries.constantCoeff_map,
        (hTay _).constantCoeff_apply, hj, RingHom.pi_apply,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hTh0]
    · intro i
      simp only [RingHom.comp_apply]
      obtain ⟨T, hT, hθC⟩ := hθ.exists_taylor
      by_cases hiZ : i ∈ Z
      · have hiZ' : i ∈ (Zᶜ : Set β)ᶜ := by simpa using hiZ
        have hby : algebraMap R y.ResidueField (b i) = 0 :=
          Ideal.algebraMap_residueField_eq_zero.mpr (hy ▸ Ideal.subset_span ⟨i, hiZ, rfl⟩)
        have h1 : Thy (b i) = MvPowerSeries.X ⟨i, hiZ'⟩ := by
          simp only [Thy, RingHom.comp_apply, (hTay _).apply_of_mem i hiZ', map_add,
            MvPowerSeries.map_C, MvPowerSeries.map_X, hby, map_zero, zero_add]
          rfl
        rw [h1, hθ.apply_X]
        have h2 : ∀ᶠ x in (U : Filter I), RingHom.pi Th (b i) x =
            (fun _ => MvPowerSeries.X (Sum.inl ⟨i, hiZ'⟩)) x := by
          filter_upwards [he₀] with x hx
          rw [RingHom.pi_apply, hThB1 x hx i (hZB x hiZ),
            Ideal.algebraMap_residueField_eq_zero.mpr (x.2.1 (hy ▸ Ideal.subset_span ⟨i, hiZ, rfl⟩)),
            map_zero, zero_add]
          congr 1
          exact (Equiv.symm_apply_eq _).mpr rfl
        rw [genericity_powerSeriesHom_congr U hΦ h2, genericity_powerSeriesHom_X U hΦ]
      · let i' : ↥(Zᶜ : Set β) := ⟨i, hiZ⟩
        have hiZ' : i ∉ (Zᶜ : Set β)ᶜ := by simpa using hiZ
        have h1 : Thy (b i) = MvPowerSeries.C (algebraMap R y.ResidueField (b i)) := by
          simp only [Thy, RingHom.comp_apply, (hTay _).apply_of_not_mem i hiZ',
            MvPowerSeries.map_C]
        rw [h1, hθC]
        by_cases his : i' ∈ s
        · obtain ⟨jj, hjj⟩ := his
          have hT1 := hT.apply_of_mem i' ⟨jj, hjj⟩
          rw [hT1, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, hj]
          have hsymm : (Equiv.ofInjective i₁ hi₁inj).symm ⟨i', ⟨jj, hjj⟩⟩ = jj :=
            (Equiv.symm_apply_eq _).mpr (Subtype.ext hjj.symm)
          have h2 : ∀ᶠ x in (U : Filter I), RingHom.pi Th (b i) x =
              (((fun x => MvPowerSeries.C (algebraMap R (K x) (b i))) +
                fun x => (MvPowerSeries.X (Sum.inr (Sum.inl (⟨i', ⟨jj, hjj⟩⟩ : ↥s))) :
                  MvPowerSeries (↥((Zᶜ : Set β)ᶜ) ⊕ (↥s ⊕ σ')) (K x))) :
                ∀ x : I, MvPowerSeries (↥((Zᶜ : Set β)ᶜ) ⊕ (↥s ⊕ σ')) (K x)) x := by
            filter_upwards [he₀, hi₁ jj] with x hx hxj
            have hiB : i ∈ (B x)ᶜ := by
              have := ((hιx x hx).2 i').mpr ⟨jj.1, hxj.trans hjj⟩
              exact this
            rw [RingHom.pi_apply, hThB1 x hx i hiB]
            simp only [Pi.add_apply]
            congr 2
            refine (Equiv.symm_apply_eq _).mpr ?_
            apply Subtype.ext
            simp only [ex, Equiv.ofBijective_apply, fw, Sum.elim_inr, eF, Equiv.symm_trans_apply,
              Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_symm, hsymm]
            rw [Equiv.symm_symm, Equiv.sumCompl_apply_inl]
            exact (congrArg Subtype.val (hxj.trans hjj)).symm
          rw [genericity_powerSeriesHom_congr U hΦ h2, map_add, genericity_powerSeriesHom_C U hΦ,
            genericity_powerSeriesHom_X U hΦ]
        · rw [hT.apply_of_not_mem i' his, MvPowerSeries.map_C, hj]
          have h2 : ∀ᶠ x in (U : Filter I), RingHom.pi Th (b i) x =
              (fun x => MvPowerSeries.C (algebraMap R (K x) (b i))) x := by
            filter_upwards [he₀, hnots i' his] with x hx hxB
            rw [RingHom.pi_apply, hThB2 x hx i (fun h => h hxB)]
          rw [genericity_powerSeriesHom_congr U hΦ h2, genericity_powerSeriesHom_C U hΦ]

  have hF : F.map (Φ.comp (RingHom.pi Th)) = (F.map Thy).map θ := by
    rw [MonicSystem.map_map, hcomp]
  have hζN : Fintype.card ↥((Zᶜ : Set β)ᶜ) ≤ N :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans hVcard
  have heq := (F.map Thy).inv_map_of_isTayMap g hg hζN hθ hcardTay
  rw [ENNReal.ofReal_toReal hinv, hF, heq] at hlimit
  exact lt_irrefl _ (hyle.trans_lt hlimit)

end LargeCharacteristic

end
