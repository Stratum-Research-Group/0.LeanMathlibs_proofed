import Foliation.AllRanks.Local.Slicing.KummerSubfieldReduction
import Foliation.AllRanks.Local.GradedData.KummerCharacterInjective
import Foliation.AllRanks.Local.GradedData.KummerGradingLocal
import Foliation.AllRanks.Local.GradedData.KummerGradingRegular

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.CompleteModels Statement.RationalCharts Slicing Curves.LocalToGlobal

section Glue

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E] (K : IntermediateField k E)

theorem coe_laurentMonomial (Kq : IntermediateField K E) {r : ℕ} (n' : Fin r → Kq) (a : Fin r → ℤ) :
    ((GradedData.laurentMonomial n' a : Kq) : E) = laurentMonomial (fun i => (n' i : E)) a := by
  unfold GradedData.laurentMonomial laurentMonomial
  push_cast
  rfl

theorem elem_mem_iff (Kq : IntermediateField K E) (x : Kq) : GradedData.IsInBaseField (K := K) x ↔ (x : E) ∈ K := by
  constructor
  · rintro ⟨c, rfl⟩
    exact c.2
  · intro h
    exact ⟨⟨x, h⟩, Subtype.ext rfl⟩

theorem coe_algebraMap_tower_intermediateField (Kq : IntermediateField K E) (c : K) : ((algebraMap K Kq c : Kq) : E) = (c : E) := rfl

end Glue

section Main

variable (k : Type u) [Field k] [CharZero k]

def WeakDataMonomialRelationFull : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E] (K : IntermediateField k E) (A : Subalgebra k E) (q : Ideal A),
    IsAlgClosed E → Algebra.IsAlgebraic K E → (A : Set E) ⊆ K → A.FG → IsIntegrallyClosed A →
    (∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) → q.IsPrime →
    ∀ (r m : ℕ) (G n : Fin r → E), IsWeakKummerData K (Statement.RationalCharts.localizationAt A q) G n m →
    ∃ ups n' : Fin r → E, (∀ i, n' i = ups i * n i) ∧ (∀ i, IsUnitIn (Statement.RationalCharts.localizationAt A q) (ups i ^ m)) ∧
      (∀ i, n' i ≠ 0) ∧
      let Osh' : Subalgebra k E := (integralClosure (Statement.RationalCharts.localizationAt A q) E).restrictScalars k ⊓
        ((IntermediateField.adjoin K (Set.range n')).restrictScalars k).toSubalgebra
      (∀ (s : Finset (Fin r → ℤ)), (∀ c ∈ s, ∀ c' ∈ s, laurentMonomial n' (c - c') ∈ K → c = c') →
        ∀ f : (Fin r → ℤ) → E, (∀ c ∈ s, f c ∈ K) → ∑ c ∈ s, f c * laurentMonomial n' c = 0 → ∀ c ∈ s, f c = 0) ∧
      (∀ o ∈ Osh', ∃ (s : Finset (Fin r → ℤ)) (f : (Fin r → ℤ) → E),
        (∀ c ∈ s, f c ∈ K ∧ f c * laurentMonomial n' c ∈ Osh') ∧ o = ∑ c ∈ s, f c * laurentMonomial n' c) ∧
      IsPartOfRegularParams Osh' n' (fun g => ∃ c : Fin r → ℤ, ∃ k₀ ∈ K, g = k₀ * laurentMonomial n' c) ∧
      (∀ z, (z ∈ Osh' ∧ z ∈ K) ↔ z ∈ Statement.RationalCharts.localizationAt A q) ∧
      (∀ z ∈ Osh', ∃ a ∈ Statement.RationalCharts.localizationAt A q, IsInMaximalIdeal Osh' (z - a))

theorem weakDataMonomialRelationFull_of_renaming (h4 : GradedData.KummerRootsRenormalise.{u}) : WeakDataMonomialRelationFull.{u} k := by
  intro E _ _ K A q hE _ hAK hfg hic hfrac hq r m G n hW
  set O := Statement.RationalCharts.localizationAt A q with hOdef
  have hOK : ∀ x ∈ O, x ∈ K := mem_of_mem_localizationAt_of_subset K A q hAK
  haveI : IsLocalRing O := isLocalRing_localizationAt A q hq
  haveI : IsNoetherianRing O := isNoetherianRing_localizationAt A q hq hfg
  haveI : IsIntegrallyClosed O := isIntegrallyClosed_localizationAt A q hq hic
  have hAO : ∀ a : A, (a : E) ∈ O := fun a => mem_localizationAt_of_mem A hq a
  have hfracO : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x hx
    exact ⟨a, hAO ⟨a, ha⟩, b, hAO ⟨b, hb⟩, hb0, rfl⟩
  obtain ⟨hm, hG, hn, hM⟩ := hW
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : NeZero (m : E) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic m E)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos m E hm))
  have hζ : IsPrimitiveRoot ζ m := (Polynomial.isRoot_cyclotomic_iff).1 hζr
  have hS := setup_kummerField K O hOK hfracO hm hζ G n hG hn
  obtain ⟨M, hMmax⟩ := Ideal.exists_maximal (Statement.RationalCharts.kummerNormalization K O n m)
  have hOP : ∀ z, z ∈ kummerNormalization K O n m ↔ algebraMap (kummerField K n m) E z ∈ Statement.RationalCharts.kummerNormalization K O n m := fun _ => Iff.rfl
  have hsurj : ∀ p ∈ Statement.RationalCharts.kummerNormalization K O n m, ∃ z, algebraMap (kummerField K n m) E z = p := fun p hp => ⟨⟨p, hp.2⟩, rfl⟩
  have hWk : GradedData.PartOfRegularParametersAt (kummerGenerators K n m) (kummerNormalization K O n m)
      (M.comap (equivOfEmbedding (algebraMap (kummerField K n m) E) (kummerNormalization K O n m) (Statement.RationalCharts.kummerNormalization K O n m) hOP hsurj)) :=
    (partOfRegularParametersAt_iff_isPartOfRegularSystem _ _ _ hOP hsurj M (kummerGenerators K n m)).2 (hM M hMmax)
  obtain ⟨υ, hυ, hL'⟩ := h4 k K (kummerField K n m) (baseSubalgebra K O) r m (kummerRadicands K O hOK G hG) (kummerGenerators K n m)
    (kummerRootOfUnity K n m ζ hζ.pow_eq_one) (kummerNormalization K O n m) _ hS hWk
  have hG0 : ∀ i, (υ i : E) * G i ∈ O := fun i => O.mul_mem (hυ i).1 (hG i)
  choose n0 hn0 using fun i => IsAlgClosed.exists_pow_nat_eq ((υ i : E) * G i) hm
  have hS0 := setup_kummerField K O hOK hfracO hm hζ (fun i => (υ i : E) * G i) n0 hG0 hn0
  have hGeq : kummerRadicands K O hOK (fun i => (υ i : E) * G i) hG0 = fun i => υ i * kummerRadicands K O hOK G hG i :=
    funext fun i => Subtype.ext rfl
  rw [hGeq] at hS0
  obtain ⟨n', hS', -, -, hH5⟩ := hL' (kummerField K n0 m) (kummerGenerators K n0 m) (kummerRootOfUnity K n0 m ζ hζ.pow_eq_one) (kummerNormalization K O n0 m) hS0
  set n'E : Fin r → E := fun i => (n' i : E) with hn'E
  have hnz : ∀ i, n i ≠ 0 := by
    obtain ⟨hr, nb, hnb, hb⟩ := hM M hMmax
    intro i h
    exact isPartOfRegularSystem_apply_ne_zero nb hb i (Subtype.ext (by rw [hnb i, h]; rfl))
  have hn'm : ∀ i, n'E i ^ m = (υ i : E) * G i := fun i => by
    have := congrArg Subtype.val (hS'.2.2.2.2.2.2.1 i)
    exact this
  have hGz : ∀ i, G i ≠ 0 := fun i => by rw [← hn i]; exact pow_ne_zero _ (hnz i)
  have hυz : ∀ i, (υ i : E) ≠ 0 := fun i h => (hυ i).2.1 (Subtype.ext h)
  have hn'z : ∀ i, n'E i ≠ 0 := fun i h => by
    have := hn'm i
    rw [h, zero_pow hm.ne'] at this
    exact mul_ne_zero (hυz i) (hGz i) this.symm

  have hadj : ∀ z : kummerField K n0 m, z ∈ IntermediateField.adjoin K (Set.range n') ↔
      (z : E) ∈ IntermediateField.adjoin K (Set.range n'E) := by
    intro z
    have h1 : (IntermediateField.adjoin K (Set.range n')).map (kummerField K n0 m).val =
        IntermediateField.adjoin K (Set.range n'E) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
    rw [← h1, IntermediateField.mem_map]
    constructor
    · intro hz; exact ⟨z, hz, rfl⟩
    · rintro ⟨w, hw, hwz⟩
      have : w = z := Subtype.ext hwz
      rw [← this]; exact hw
  refine ⟨fun i => n'E i / n i, n'E, fun i => (div_mul_cancel₀ _ (hnz i)).symm, fun i => ?_, hn'z, ?_⟩
  · have e : (n'E i / n i) ^ m = (υ i : E) := by
      rw [div_pow, hn'm, hn i, mul_div_assoc, div_self (hGz i), mul_one]
    rw [e]
    refine ⟨(hυ i).1, hυz i, ?_⟩
    have := (hυ i).2.2
    have e2 : (((υ i)⁻¹ : K) : E) = (υ i : E)⁻¹ := by simp
    rw [← e2]; exact this
  intro Osh'
  have hOP1 : ∀ z, z ∈ GradedData.normalisationInKummerField (baseSubalgebra K O) n' ↔ algebraMap (kummerField K n0 m) E z ∈ Osh' := by
    intro z
    unfold GradedData.normalisationInKummerField
    rw [mem_kummerIntegralClosure]
    show _ ↔ (z : E) ∈ (integralClosure O E).restrictScalars k ∧
      (z : E) ∈ IntermediateField.adjoin K (Set.range n'E)
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff, hadj, isIntegral_iff_isIntegralOverSubalgebra_baseSubalgebra K O hOK,
      ← isIntegralOverSubalgebra_coe_iff, ← mem_normalizationInExtension_iff]
    have : IsIntegral (GradedData.baseRingInExtension (baseSubalgebra K O)) z ↔ z ∈ normalizationInExtension (L := kummerField K n0 m) (baseSubalgebra K O) :=
      ⟨GradedData.mem_otv_of_isIntegral, GradedData.isIntegral_of_mem_otv⟩
    rw [this, and_comm]
  have hsurj1 : ∀ p ∈ Osh', ∃ z, algebraMap (kummerField K n0 m) E z = p := by
    intro p hp
    have hle : IntermediateField.adjoin K (Set.range n'E) ≤ kummerField K n0 m := by
      rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact (n' i).2
    exact ⟨⟨p, hle hp.2⟩, rfl⟩
  set e1 := equivOfEmbedding (algebraMap (kummerField K n0 m) E) _ Osh' hOP1 hsurj1 with he1
  obtain ⟨M1, hM1⟩ := Ideal.exists_maximal (kummerNormalization K O n0 m)
  have H5 := (hH5 M1 hM1).1
  have L51 := GradedData.kummerFieldMonomialDecomposition k K (kummerField K n0 m) (baseSubalgebra K O) r m _ n'
    (kummerRootOfUnity K n0 m ζ hζ.pow_eq_one) (kummerNormalization K O n0 m) M1 H5
  have L52 := GradedData.kummerNormalisationGraded k K (kummerField K n0 m) (baseSubalgebra K O) r m _ n'
    (kummerRootOfUnity K n0 m ζ hζ.pow_eq_one) (kummerNormalization K O n0 m) M1 H5
  have L53 := GradedData.kummerNormalisationLocal k K (kummerField K n0 m) (baseSubalgebra K O) r m _ n'
    (kummerRootOfUnity K n0 m ζ hζ.pow_eq_one) (kummerNormalization K O n0 m) M1 H5
  have L54 := GradedData.kummerNormalisationRegularEssEtale k K (kummerField K n0 m) (baseSubalgebra K O) r m _ n'
    (kummerRootOfUnity K n0 m ζ hζ.pow_eq_one) (kummerNormalization K O n0 m) M1 H5
  have L55 := GradedData.kummerNormalisationRegularParameters k K (kummerField K n0 m) (baseSubalgebra K O) r m _ n'
    (kummerRootOfUnity K n0 m ζ hζ.pow_eq_one) (kummerNormalization K O n0 m) M1 H5
  haveI : IsLocalRing (GradedData.normalisationInKummerField (baseSubalgebra K O) n') := L53.1
  haveI : IsLocalRing Osh' := IsLocalRing.of_surjective' e1.toRingHom e1.surjective
  have hmon : ∀ a, ((GradedData.laurentMonomial n' a : kummerField K n0 m) : E) = laurentMonomial n'E a := fun a => coe_laurentMonomial K _ n' a
  have hMI : ∀ a, a ∈ GradedData.inertiaInvariantExponents (K := K) n' (kummerNormalization K O n0 m) M1 ↔ laurentMonomial n'E a ∈ K := by
    intro a
    rw [← H5.2.2 a, elem_mem_iff, hmon]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    intro s hs f hf hsum c hc
    classical
    let cc : (Fin r → ℤ) → K := fun a => if h : f a ∈ K then ⟨f a, h⟩ else 0
    have hcc : ∀ a ∈ s, ((cc a : K) : E) = f a := fun a ha => by simp [cc, dif_pos (hf a ha)]
    have hne : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a - b ∉ GradedData.inertiaInvariantExponents (K := K) n' (kummerNormalization K O n0 m) M1 := by
      intro a ha b hb hab hmem
      exact hab (hs a ha b hb ((hMI _).1 hmem))
    have hsum' : ∑ a ∈ s, algebraMap K (kummerField K n0 m) (cc a) * GradedData.laurentMonomial n' a = 0 := by
      apply Subtype.ext
      rw [show ((0 : kummerField K n0 m) : E) = 0 from rfl, ← hsum]
      refine (map_sum (kummerField K n0 m).val _ s).trans (Finset.sum_congr rfl fun a ha => ?_)
      show ((algebraMap K (kummerField K n0 m) (cc a) * GradedData.laurentMonomial n' a : kummerField K n0 m) : E) = _
      rw [IntermediateField.coe_mul, coe_algebraMap_tower_intermediateField, hmon, hcc a ha]
    have := L51.2 s cc hne hsum' c hc
    rw [← hcc c hc, this]
    rfl
  ·
    intro o ho
    classical
    obtain ⟨z0, hz0⟩ := hsurj1 o ho
    have hz0O : z0 ∈ GradedData.normalisationInKummerField (baseSubalgebra K O) n' := (hOP1 z0).2 (by rw [hz0]; exact ho)
    obtain ⟨s, f, hf, hsum⟩ := L52.1 z0 hz0O
    let F : (Fin r → ℤ) → K := fun a => if h : a ∈ s then (hf a h).2.choose else 0
    have hF : ∀ a ∈ s, f a = algebraMap K (kummerField K n0 m) (F a) * GradedData.laurentMonomial n' a := fun a ha => by
      simp only [F, dif_pos ha]; exact (hf a ha).2.choose_spec
    have hFE : ∀ a ∈ s, algebraMap (kummerField K n0 m) E (f a) = (F a : E) * laurentMonomial n'E a := fun a ha => by
      rw [hF a ha]
      show ((algebraMap K (kummerField K n0 m) (F a) * GradedData.laurentMonomial n' a : kummerField K n0 m) : E) = _
      rw [IntermediateField.coe_mul, coe_algebraMap_tower_intermediateField, hmon]
    refine ⟨s, fun a => (F a : E), fun a ha => ⟨(F a).2, ?_⟩, ?_⟩
    · rw [← hFE a ha]; exact (hOP1 (f a)).1 (hf a ha).1
    · rw [← hz0, hsum, map_sum]
      exact Finset.sum_congr rfl fun a ha => hFE a ha
  ·
    haveI hregO : IsRegularLocalRing (GradedData.normalisationInKummerField (baseSubalgebra K O) n') := L54.2.1
    haveI : IsRegularLocalRing Osh' := IsRegularLocalRing.of_ringEquiv e1
    set e := (maximalIdeal (GradedData.normalisationInKummerField (baseSubalgebra K O) n')).spanFinrank with he
    have hdimO : ringKrullDim (GradedData.normalisationInKummerField (baseSubalgebra K O) n') = e :=
      (IsRegularLocalRing.spanFinrank_maximalIdeal (R := GradedData.normalisationInKummerField (baseSubalgebra K O) n')).symm
    have hdimy : ringKrullDim (baseSubalgebra K O) = e := by rw [← L54.2.2.1, hdimO]
    obtain ⟨hr, N, hNn, hNh, hNspan⟩ := L55 e hdimy
    have hnO : ∀ i, n'E i ∈ Osh' := fun i => (hOP1 (n' i)).1 (L54.2.2.2.1 i).1
    have hNO : ∀ l, (N l : E) ∈ Osh' := fun l => (hOP1 (N l)).1 (hNh l).1
    let fb : Fin r → Osh' := fun i => ⟨n'E i, hnO i⟩
    let nl : Fin (e - r) → Osh' := fun l => ⟨(N ⟨r + l, by omega⟩ : E), hNO _⟩
    refine ⟨inferInstance, fb, fun i => rfl, e - r, nl, ?_, ?_, ?_⟩
    · intro l
      obtain ⟨c, a, hc⟩ := (hNh ⟨r + l, by omega⟩).2
      refine ⟨a, (c : E), c.2, ?_⟩
      show (N ⟨r + l, _⟩ : E) = _
      rw [hc, IntermediateField.coe_mul, coe_algebraMap_tower_intermediateField, hmon]
    · let S0 : Set (GradedData.normalisationInKummerField (baseSubalgebra K O) n') := {z | ∃ l, (z : kummerField K n0 m) = N l}
      have hS : Set.range fb ∪ Set.range nl = e1 '' S0 := by
        ext w
        constructor
        · rintro (⟨i, rfl⟩ | ⟨l, rfl⟩)
          · exact ⟨⟨n' i, (L54.2.2.2.1 i).1⟩, ⟨Fin.castLE hr i, (hNn i).symm⟩, Subtype.ext rfl⟩
          · exact ⟨⟨N ⟨r + l, by omega⟩, (hNh _).1⟩, ⟨_, rfl⟩, Subtype.ext rfl⟩
        · rintro ⟨z, ⟨l, hl⟩, rfl⟩
          by_cases hlr : (l : ℕ) < r
          · left
            refine ⟨⟨l, hlr⟩, Subtype.ext ?_⟩
            show ((n' ⟨l, hlr⟩ : kummerField K n0 m) : E) = ((z : kummerField K n0 m) : E)
            rw [hl, ← hNn ⟨l, hlr⟩]
            rfl
          · right
            refine ⟨⟨l - r, by omega⟩, Subtype.ext ?_⟩
            show (N ⟨r + (l - r), _⟩ : E) = ((z : kummerField K n0 m) : E)
            rw [hl]
            congr 2
            ext
            simp only
            omega
      ext x
      rw [hS, ← Ideal.map_span, Ideal.mem_map_of_equiv, ← isNonunitIn_iff_mem_maximalIdeal]
      constructor
      · rintro ⟨x0, hx0, rfl⟩
        exact (isNonunitIn_iff_of_embedding _ _ Osh' hOP1 hsurj1 _).1 ((hNspan x0).1 hx0)
      · intro hx
        refine ⟨e1.symm x, (hNspan _).2 ?_, e1.apply_symm_apply x⟩
        rw [isNonunitIn_iff_of_embedding _ _ Osh' hOP1 hsurj1]
        have : ((e1 (e1.symm x) : Osh') : E) =
            algebraMap (kummerField K n0 m) E ((e1.symm x : GradedData.normalisationInKummerField (baseSubalgebra K O) n') : kummerField K n0 m) := rfl
        rw [← this, e1.apply_symm_apply]
        exact hx
    · rw [Fintype.card_fin, Nat.add_sub_cancel' hr, ← ringKrullDim_eq_of_ringEquiv e1, hdimO]
      rfl
  ·
    intro z
    constructor
    · rintro ⟨hz, hzK⟩
      obtain ⟨z0, hz0⟩ := hsurj1 z hz
      have hz0O := (hOP1 z0).2 (by rw [hz0]; exact hz)
      have e : z0 = algebraMap K (kummerField K n0 m) ⟨z, hzK⟩ := Subtype.ext hz0
      rw [e] at hz0O
      exact (L52.2.1 ⟨z, hzK⟩).1 hz0O
    · intro hz
      have hI : IsIntegral O z := by
        have : IsIntegral O (algebraMap O E ⟨z, hz⟩) := isIntegral_algebraMap
        exact this
      exact ⟨⟨hI, IntermediateField.algebraMap_mem _ (⟨z, hOK z hz⟩ : K)⟩, hOK z hz⟩
  ·
    intro z hz
    obtain ⟨z0, hz0⟩ := hsurj1 z hz
    have hz0O : z0 ∈ GradedData.normalisationInKummerField (baseSubalgebra K O) n' := (hOP1 z0).2 (by rw [hz0]; exact hz)
    obtain ⟨g, hg, hgn⟩ := L53.2.1 z0 hz0O
    have hgI : IsIntegral O (g : E) := by
      have : IsIntegral O (algebraMap O E ⟨g, hg⟩) := isIntegral_algebraMap
      exact this
    have hgO' : (g : E) ∈ Osh' := ⟨hgI, IntermediateField.algebraMap_mem _ g⟩
    refine ⟨(g : E), hg, Osh'.sub_mem hz hgO', ?_⟩
    rintro ⟨-, h0, hinv⟩
    have := (isNonunitIn_iff_of_embedding (algebraMap (kummerField K n0 m) E) _ Osh' hOP1 hsurj1 _).1 hgn
    rw [map_sub, hz0, ← IsScalarTower.algebraMap_apply] at this
    rcases this with h | h
    · exact h0 h
    · exact h hinv

end Main

end Foliation.AllRanks.Local.Slicing
