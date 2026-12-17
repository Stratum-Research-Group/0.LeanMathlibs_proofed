import LargeCharacteristic.CharZero.GenericZeroLimitStep
import LargeCharacteristic.CharZero.GenericZeroLimitUltra
import LargeCharacteristic.Excellent.Defs

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.CharZero

theorem genericZeroLimit_exists_not_mem (k : Type u) [Field k] [CharZero k] {N : ℕ} [NeZero N]
    {R : Type u} [CommRing R] [Algebra k R] [IsRegularRing R] (hR : IsExcellentRing R) {ι : Type*}
    [Finite ι] (y : Ideal R) [y.IsPrime] {h : ℕ} (z : Fin h → R) (hyz : y = Ideal.span (Set.range z))
    (hh : y.height = h) (hC : IsRegularRing (R ⧸ y)) (F : MonicSystem R ι) (g : Gauge N)
    (hg : GoodLarge g) (hinv : Excellent.excInvAtPrime F g y ≠ ⊤) :
    ∃ a : R, a ∉ y ∧ ∀ (x : Ideal R) (_ : x.IsPrime), y ≤ x →
      ringKrullDim (Localization.AtPrime x) ≤ ((N - 1 : ℕ) : WithBot ℕ∞) →
      Excellent.excInvAtPrime F g x < Excellent.excInvAtPrime F g y → a ∈ x := by
  classical
  clear hR
  by_contra hcon
  push Not at hcon
  let I : Type u := {x : PrimeSpectrum R // y ≤ x.asIdeal ∧
    ringKrullDim (Localization.AtPrime x.asIdeal) ≤ ((N - 1 : ℕ) : WithBot ℕ∞) ∧
    Excellent.excInvAtPrime F g x.asIdeal < Excellent.excInvAtPrime F g y}
  let S : {a : R // a ∉ y} → Set I := fun a => {x | a.1 ∉ x.1.asIdeal}
  have hS : ∀ a, (S a).Nonempty := by
    intro a
    obtain ⟨x, hxp, hyx, hdim, hlt, hax⟩ := hcon a.1 a.2
    exact ⟨⟨⟨x, hxp⟩, hyx, hdim, hlt⟩, hax⟩
  have : Nonempty {a : R // a ∉ y} :=
    ⟨⟨1, fun h => (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one y).mpr h)⟩⟩
  have hdir : Directed (· ≥ ·) fun a => Filter.principal (S a) := by
    intro a a'
    refine ⟨⟨a.1 * a'.1, fun h => ?_⟩, ?_, ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h with h' | h'
      · exact a.2 h'
      · exact a'.2 h'
    · exact Filter.principal_mono.mpr fun x hx h => hx (Ideal.mul_mem_right _ _ h)
    · exact Filter.principal_mono.mpr fun x hx h => hx (Ideal.mul_mem_left _ _ h)
  have : (⨅ a, Filter.principal (S a)).NeBot :=
    Filter.iInf_neBot_of_directed' hdir fun a => Filter.principal_neBot_iff.mpr (hS a)
  let U : Ultrafilter I := Ultrafilter.of (⨅ a, Filter.principal (S a))
  have hU : ∀ a : R, a ∉ y → ∀ᶠ x in (U : Filter I), a ∉ x.1.asIdeal := fun a ha =>
    Ultrafilter.of_le _ (Filter.mem_iInf_of_mem ⟨a, ha⟩ (Filter.mem_principal_self _))

  have hid : ∀ i : I, ∃ (e : ℕ) (ψ : Localization.AtPrime i.1.asIdeal →+*
      MvPowerSeries (Fin h ⊕ Fin e) i.1.asIdeal.ResidueField),
      LocalInvariant.IsLocalCompletion ψ ∧
      (∀ j, ψ (algebraMap R (Localization.AtPrime i.1.asIdeal) (z j)) =
        MvPowerSeries.X (Sum.inl j)) ∧
      ringKrullDim (Localization.AtPrime i.1.asIdeal) = ((h + e : ℕ) : WithBot ℕ∞) :=
    fun i => genericZeroLimit_exists_identification k y z hyz hh hC i.1.asIdeal i.2.1
  choose e ψ hψc hψz hψd using hid
  have heN : ∀ i : I, h + e i ≤ N - 1 := by
    intro i
    have h2 := i.2.2.1
    rw [hψd i] at h2
    exact_mod_cast h2
  obtain ⟨e₀, -, he₀⟩ := genericity_eventually_eq_of_finite U (f := e) (S := Set.Iic N)
    (Set.finite_Iic N) (Filter.Eventually.of_forall fun i => by
      show e i ≤ N
      have := heN i
      omega)
  obtain ⟨i₁, hi₁⟩ := he₀.exists
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : h + e₀ + 1 ≤ N := by
    have := heN i₁
    rw [hi₁] at this
    omega

  let ψ' : ∀ i : I, Localization.AtPrime i.1.asIdeal →+*
      MvPowerSeries (Fin h ⊕ Fin e₀) i.1.asIdeal.ResidueField := fun i =>
    if hi : e i = e₀ then hi ▸ ψ i else MvPowerSeries.C.comp (IsLocalRing.residue _)
  have htr : ∀ i : I, ∀ (m : ℕ) (hm : e i = m),
      LocalInvariant.IsLocalCompletion (hm ▸ ψ i) ∧
      (∀ j, (hm ▸ ψ i) (algebraMap R (Localization.AtPrime i.1.asIdeal) (z j)) =
        MvPowerSeries.X (Sum.inl j)) ∧
      (F.map ((hm ▸ ψ i).comp (algebraMap R (Localization.AtPrime i.1.asIdeal)))).inv g =
        (F.map ((ψ i).comp (algebraMap R (Localization.AtPrime i.1.asIdeal)))).inv g := by
    intro i m hm
    subst hm
    exact ⟨hψc i, hψz i, rfl⟩
  have hψ' : ∀ᶠ i in (U : Filter I), LocalInvariant.IsLocalCompletion (ψ' i) ∧
      ∀ j, ψ' i (algebraMap R (Localization.AtPrime i.1.asIdeal) (z j)) =
        MvPowerSeries.X (Sum.inl j) := by
    filter_upwards [he₀] with i hi
    simp only [ψ', dif_pos hi]
    exact ⟨(htr i e₀ hi).1, (htr i e₀ hi).2.1⟩
  have hK0 : ∀ i : I, CharZero i.1.asIdeal.ResidueField := fun i =>
    genericZeroLimit_charZero_of_ringHom
      ((algebraMap R i.1.asIdeal.ResidueField).comp (algebraMap k R))
  have hinvx : ∀ᶠ i in (U : Filter I),
      (F.map ((ψ' i).comp (algebraMap R (Localization.AtPrime i.1.asIdeal)))).inv g <
        ENNReal.ofReal (Excellent.excInvAtPrime F g y).toReal := by
    rw [ENNReal.ofReal_toReal hinv]
    filter_upwards [he₀] with i hi
    simp only [ψ', dif_pos hi]
    rw [(htr i e₀ hi).2.2,
      ← Excellent.excInvAtPrime_eq_of_isLocalCompletion' F g i.1.asIdeal (ψ i) (hψc i)]
    exact i.2.2.2
  obtain ⟨Φ, hΦ⟩ := ultraproduct_exists_powerSeriesHom (U := U)
    (K := fun i : I => i.1.asIdeal.ResidueField) (Fin h ⊕ Fin e₀)
  have hV : Fintype.card (Fin h ⊕ Fin e₀) ≤ N := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega

  have hlim := genericZeroLimit_inv_ultraproduct_lt U F g hg hV
    (fun i => (ψ' i).comp (algebraMap R (Localization.AtPrime i.1.asIdeal))) hΦ _ hinvx

  obtain ⟨ψy, hψy, hψyz⟩ := genericZeroLimit_identification_at k y z hyz hh
  have hL0 : CharZero (Ultraproduct U fun i : I => i.1.asIdeal.ResidueField) :=
    genericZeroLimit_charZero_of_ringHom
      ((Ultraproduct.mk U fun i : I => i.1.asIdeal.ResidueField).comp
        (RingHom.pi fun i : I => (algebraMap R i.1.asIdeal.ResidueField).comp (algebraMap k R)))
  let Th := Φ.comp (RingHom.pi fun i : I =>
    (ψ' i).comp (algebraMap R (Localization.AtPrime i.1.asIdeal)))
  have hz : ∀ j, Th (z j) = MvPowerSeries.X (Sum.inl j) := by
    intro j
    show Φ (fun i => ψ' i (algebraMap R (Localization.AtPrime i.1.asIdeal) (z j))) = _
    rw [genericity_powerSeriesHom_congr U hΦ (f' := fun _ => MvPowerSeries.X (Sum.inl j))
      (by filter_upwards [hψ'] with i hi; exact hi.2 j)]
    exact genericity_powerSeriesHom_X U hΦ _
  have hunit : ∀ a, a ∉ y → IsUnit (Th a) := by
    intro a ha
    show IsUnit (Φ (fun i => ψ' i (algebraMap R (Localization.AtPrime i.1.asIdeal) a)))
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hΦ, isUnit_iff_ne_zero]
    apply genericity_mk_ne_zero U
    filter_upwards [hU a ha] with i hai
    have hu : IsUnit (algebraMap R (Localization.AtPrime i.1.asIdeal) a) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ i.1.asIdeal a).mpr hai
    have hu' := hu.map (ψ' i)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at hu'
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have heq := genericZeroLimit_inv_eq_of_isUnit k g hg F y z hyz ψy hψy hψyz
    (by omega : h + e₀ ≤ N) Th hunit hz
  have hy1 : Excellent.excInvAtPrime F g y ≤
      (F.map (ψy.comp (algebraMap R (Localization.AtPrime y)))).inv g :=
    iInf_le_of_le h (iInf_le_of_le ψy (iInf_le_of_le hψy le_rfl))
  rw [ENNReal.ofReal_toReal hinv] at hlim
  exact lt_irrefl _ ((hy1.trans heq.symm.le).trans_lt hlim)

end LargeCharacteristic.CharZero

end
