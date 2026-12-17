import LargeCharacteristic.LimitLemma.Hasse.NuHasse

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace UbarHasse

open ExpansionSmall

variable {p n : ℕ} (S : Setting.{u} p n)

theorem ser_algEquiv_C (ψ : S.Ser ≃ₐ[S.k] S.Ser) (a : S.k) : ψ (C a) = C a := by
  have h1 := ψ.commutes a
  rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1

theorem lam_algEquiv_C (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (a : PowerSeries S.k) :
    φ (C a) = C a := by
  have h1 := φ.commutes a
  rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1

def lift : S.Ser →+* S.Lam :=
  MvPowerSeries.map (PowerSeries.C (R := S.k))

theorem red_lift (h : S.Ser) : S.red (lift S h) = h := by
  ext c
  simp [Setting.red, lift]

theorem red_surjective : Function.Surjective S.red := fun h => ⟨lift S h, red_lift S h⟩

theorem eq_zero_of_forall_mem_pow {x : S.Ser}
    (hx : ∀ N : ℕ, x ∈ seriesMaximalIdeal (Fin n) S.k ^ N) : x = 0 := by
  ext c
  have h1 : (((c.degree + 1 : ℕ)) : ℕ∞) ≤ x.order := (le_seriesOrder_iff_mem_pow _ _).2 (hx _)
  rw [map_zero]
  exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) h1)

theorem red_algEquiv {Xc : Fin n → S.Lam} (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam)
    (hφ : ∀ i, φ (X i) = Xc i) (ψ : S.Ser ≃ₐ[S.k] S.Ser) (hψ : ∀ i, ψ (X i) = S.red (Xc i))
    (g : S.Lam) : S.red (φ g) = ψ (S.red g) := by
  have hψm : ∀ j, ψ (X j) ∈ seriesMaximalIdeal (Fin n) S.k := fun j => by
    have h1 := FormalInverseFunction.algEquiv_mem_pow ψ (n := 1) (g := X j)
      (by rw [pow_one]; exact X_mem_seriesMaximalIdeal j)
    rwa [pow_one] at h1
  have hext : S.red.comp (φ : S.Lam →+* S.Lam) = (ψ : S.Ser →+* S.Ser).comp S.red := by
    refine ringHom_ext_of_filtration _ _
      (fun N => (seriesMaximalIdeal (Fin n) S.k ^ N).toAddSubgroup) ?_ ?_ ?_ ?_ ?_
    · intro a
      show S.red (φ (C a)) = ψ (S.red (C a))
      rw [lam_algEquiv_C, Setting.red, map_C, ser_algEquiv_C]
    · intro j
      show S.red (φ (X j)) = ψ (S.red (X j))
      rw [hφ, Setting.red, map_X, hψ]
      rfl
    · intro f
      simp
    · intro N j x hx
      show ψ (S.red (X j)) * x ∈ (seriesMaximalIdeal (Fin n) S.k ^ (N + 1))
      rw [Setting.red, map_X, pow_succ']
      exact Ideal.mul_mem_mul (hψm j) hx
    · exact fun x hx => eq_zero_of_forall_mem_pow S hx
  exact RingHom.congr_fun hext g

theorem red_hasseDerivRing (μ : Fin n →₀ ℕ) (g : S.Lam) :
    S.red (hasseDerivRing μ g) = hasseDeriv μ (S.red g) := by
  rw [Setting.red, HasseRing.map_hasseDerivRing, HasseRing.hasseDerivRing_eq_hasseDeriv]

theorem red_hasseDeriv {Xc : Fin n → S.Lam} (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam)
    (hφ : ∀ i, φ (X i) = Xc i) (ψ : S.Ser ≃ₐ[S.k] S.Ser) (hψ : ∀ i, ψ (X i) = S.red (Xc i))
    (μ : Fin n →₀ ℕ) (g : S.Lam) :
    S.red (φ (hasseDerivRing μ (φ.symm g))) = ψ (hasseDeriv μ (ψ.symm (S.red g))) := by
  have h1 : S.red (φ.symm g) = ψ.symm (S.red g) := by
    have h2 := red_algEquiv S φ hφ ψ hψ (φ.symm g)
    rw [φ.apply_symm_apply] at h2
    rw [h2, AlgEquiv.symm_apply_apply]
  rw [red_algEquiv S φ hφ ψ hψ, red_hasseDerivRing, h1]

theorem exists_lift_mem_of_mem_Fbar {a : ℝ} {h : S.Ser} (hh : h ∈ S.Fbar a) :
    ∃ g ∈ S.idealL a, S.red g = h :=
  (Ideal.mem_map_iff_of_surjective S.red (red_surjective S)).1 hh

theorem ubar_le_ubar_add_of_mem {h H : S.Ser} {c : ℝ} (hc : 0 ≤ c)
    (hmem : ∀ a : ℝ≥0, c < a → h ∈ S.Fbar a → H ∈ S.Fbar ((a : ℝ) - c)) :
    S.ubar h ≤ S.ubar H + ENNReal.ofReal c := by
  refine iSup₂_le fun a ha => ?_
  by_cases hac : (a : ℝ) ≤ c
  · refine le_add_left ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hac
  · push Not at hac
    have hb : (0 : ℝ) ≤ a - c := by linarith
    have hH : (((a : ℝ) - c).toNNReal : ℝ≥0∞) ≤ S.ubar H :=
      le_iSup₂ (f := fun (b : ℝ≥0) (_ : H ∈ S.Fbar b) => (b : ℝ≥0∞)) _
        (by rw [Real.coe_toNNReal _ hb]; exact hmem a hac ha)
    calc (a : ℝ≥0∞) = ENNReal.ofReal ((a : ℝ) - c) + ENNReal.ofReal c := by
          rw [← ENNReal.ofReal_add hb hc, sub_add_cancel, ENNReal.ofReal_coe_nnreal]
      _ ≤ S.ubar H + ENNReal.ofReal c := by
          gcongr
          exact hH

variable {S}

theorem ubar_le_ubar_hasseDeriv (hio : S.IsExpansion S.io)
    (hExp : ∀ S' : Setting.{u} p n, ∃ φ, S'.IsExpansion φ)
    (hDVR : IsDiscreteValuationRing (integralClosure (PowerSeries S.k) S.K'))
    (hAut : ∀ Xc : Fin n → S.Lam, S.IsCoordinates Xc →
      ∃ φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam, ∀ i, φ (X i) = Xc i)
    (hpar : ∀ Xc : Fin n → S.Lam, S.IsCoordinates Xc → IsParameters (S.recentred Xc))
    {T : Fin n → S.Ser} (hT : IsParameters T) (ψ : S.Ser ≃ₐ[S.k] S.Ser)
    (hψ : ∀ i, ψ (X i) = T i) (μ : Fin n →₀ ℕ) (h : S.Ser) :
    S.ubar h ≤ S.ubar (ψ (hasseDeriv μ (ψ.symm h))) +
      ENNReal.ofReal (S.maxWeight * μ.degree) := by
  have hc : 0 ≤ S.maxWeight * μ.degree :=
    mul_nonneg (NuHasse.maxWeight_nonneg S) (Nat.cast_nonneg _)
  let Xc : Fin n → S.Lam := fun i => lift S (T i)
  have hredX : ∀ i, S.red (Xc i) = T i := fun i => red_lift S (T i)
  have hX : S.IsCoordinates Xc := by
    unfold Setting.IsCoordinates
    simpa only [hredX] using hT
  obtain ⟨φ, hφ⟩ := hAut Xc hX
  have hψ' : ∀ i, ψ (X i) = S.red (Xc i) := fun i => by rw [hψ, hredX]
  refine ubar_le_ubar_add_of_mem S hc fun a hac ha => ?_
  obtain ⟨g, hg, rfl⟩ := exists_lift_mem_of_mem_Fbar S ha
  have hv := NuHasse.nuK_le_nuK_hasseDerivRing S hio hExp hDVR hX (hpar Xc hX) φ hφ μ g
  have hga : (a : ℝ≥0∞) ≤ S.nuK g := S.centre.le_value hg
  have hb : (0 : ℝ) ≤ a - S.maxWeight * μ.degree := by linarith
  have hle : ENNReal.ofReal ((a : ℝ) - S.maxWeight * μ.degree) ≤
      S.nuK (φ (hasseDerivRing μ (φ.symm g))) := by
    refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (S.maxWeight * μ.degree))
      ENNReal.ofReal_ne_top ?_
    rw [← ENNReal.ofReal_add hb hc, sub_add_cancel, ENNReal.ofReal_coe_nnreal]
    exact hga.trans hv
  have hmem : φ (hasseDerivRing μ (φ.symm g)) ∈ S.idealL ((a : ℝ) - S.maxWeight * μ.degree) :=
    CentreLeibniz.mem_ideal_of_le_value S.centre hle
  rw [← red_hasseDeriv S φ hφ ψ hψ' μ g]
  exact Ideal.mem_map_of_mem _ hmem

theorem ubar_eq_zero_of_isUnit {u : S.Ser} (hu : IsUnit u) : S.ubar u = 0 := by
  refine le_antisymm (iSup₂_le fun a ha => ?_) bot_le
  by_contra hne
  have ha0 : (0 : ℝ) < a := by
    have h1 : (0 : ℝ≥0∞) < a := lt_of_not_ge hne
    exact_mod_cast h1
  obtain ⟨g, hg, rfl⟩ := exists_lift_mem_of_mem_Fbar S ha
  have hgu : IsUnit g := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at hu
    simpa [Setting.red] using hu
  have h1 : S.io g ∈ seriesMaximalIdeal (Fin n) S.K' :=
    S.centre.ideal_le_seriesMaximalIdeal ha0 hg
  rw [mem_seriesMaximalIdeal] at h1
  have h2 := (hgu.map S.io).map (constantCoeff (σ := Fin n) (R := S.K'))
  rw [h1] at h2
  exact not_isUnit_zero h2

theorem ubar_le_maxWeight_mul_order (hio : S.IsExpansion S.io)
    (hExp : ∀ S' : Setting.{u} p n, ∃ φ, S'.IsExpansion φ)
    (hDVR : IsDiscreteValuationRing (integralClosure (PowerSeries S.k) S.K'))
    (hAut : ∀ Xc : Fin n → S.Lam, S.IsCoordinates Xc →
      ∃ φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam, ∀ i, φ (X i) = Xc i)
    (hpar : ∀ Xc : Fin n → S.Lam, S.IsCoordinates Xc → IsParameters (S.recentred Xc))
    {h : S.Ser} (hh : h ≠ 0) :
    S.ubar h ≤ ENNReal.ofReal (S.maxWeight * (seriesOrder h).toNat) := by
  have hord : ((h.order.toNat : ℕ) : ℕ∞) = h.order :=
    ENat.natCast_toNat fun h0 => hh (MvPowerSeries.order_eq_top_iff.1 h0)
  obtain ⟨e, he, hed⟩ := MvPowerSeries.exists_coeff_ne_zero_and_order hord
  have h1 := ubar_le_ubar_hasseDeriv hio hExp hDVR hAut hpar (isParameters_X (σ := Fin n))
    AlgEquiv.refl (fun _ => rfl) e h
  simp only [AlgEquiv.refl_symm, AlgEquiv.coe_refl, id_eq] at h1
  rw [ubar_eq_zero_of_isUnit (isUnit_hasseDeriv he), zero_add] at h1
  have hde : e.degree = (seriesOrder h).toNat := by
    show e.degree = h.order.toNat
    rw [← hed]
    rfl
  rw [← hde]
  exact h1

theorem ubar_ne_top (hio : S.IsExpansion S.io)
    (hExp : ∀ S' : Setting.{u} p n, ∃ φ, S'.IsExpansion φ)
    (hDVR : IsDiscreteValuationRing (integralClosure (PowerSeries S.k) S.K'))
    (hAut : ∀ Xc : Fin n → S.Lam, S.IsCoordinates Xc →
      ∃ φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam, ∀ i, φ (X i) = Xc i)
    (hpar : ∀ Xc : Fin n → S.Lam, S.IsCoordinates Xc → IsParameters (S.recentred Xc))
    {h : S.Ser} (hh : h ≠ 0) : S.ubar h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (ubar_le_maxWeight_mul_order hio hExp hDVR hAut hpar hh)

theorem nuK_le_ubar_of_red_eq {h : S.Ser} (htop : S.ubar h ≠ ⊤) {g : S.Lam} (hg : S.red g = h) :
    S.nuK g ≤ S.ubar h := by
  have hmem : ∀ b : ℝ≥0, (b : ℝ≥0∞) ≤ S.nuK g → (b : ℝ≥0∞) ≤ S.ubar h := fun b hb => by
    have h1 : g ∈ S.idealL b :=
      CentreLeibniz.mem_ideal_of_le_value S.centre (by rw [ENNReal.ofReal_coe_nnreal]; exact hb)
    have h2 : h ∈ S.Fbar b := hg ▸ Ideal.mem_map_of_mem _ h1
    exact le_iSup₂ (f := fun (c : ℝ≥0) (_ : h ∈ S.Fbar c) => (c : ℝ≥0∞)) b h2
  by_cases hv : S.nuK g = ⊤
  · exfalso
    apply htop
    exact ENNReal.eq_top_of_forall_nnreal_le fun b => hmem b (by rw [hv]; exact le_top)
  · have h1 := hmem (S.nuK g).toNNReal (by rw [ENNReal.coe_toNNReal hv])
    rwa [ENNReal.coe_toNNReal hv] at h1

theorem exists_lift_nuK_eq_ubar (htop : ∀ h : S.Ser, h ≠ 0 → S.ubar h ≠ ⊤)
    (hfin : ∀ a : ℝ, (Set.range S.nuK ∩ Set.Iic (ENNReal.ofReal a)).Finite)
    {h : S.Ser} (hh : h ≠ 0) : ∃ h' : S.Lam, S.red h' = h ∧ S.nuK h' = S.ubar h := by
  have ht := htop h hh
  have hA : (S.nuK '' {g | S.red g = h}).Finite := by
    refine (hfin (S.ubar h).toReal).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨⟨g, rfl⟩, ?_⟩
    rw [Set.mem_Iic, ENNReal.ofReal_toReal ht]
    exact nuK_le_ubar_of_red_eq ht hg
  have hne : (S.nuK '' {g | S.red g = h}).Nonempty := ⟨_, lift S h, red_lift S h, rfl⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, hmax⟩ := Set.exists_max_image _ id hA hne
  refine ⟨g, hg, le_antisymm (nuK_le_ubar_of_red_eq ht hg) (iSup₂_le fun a ha => ?_)⟩
  obtain ⟨g', hg', hg'h⟩ := exists_lift_mem_of_mem_Fbar S ha
  exact (S.centre.le_value hg').trans (hmax _ ⟨g', hg'h, rfl⟩)

end UbarHasse

end LimitLemma

end LargeCharacteristic

end
