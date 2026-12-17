import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.RankOneBase
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.VertexValuationsFinite

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def evalInteger (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K] {m : ℕ} (a : Fin m → K) :
    MvPolynomial (Fin m) g.vE.integer →+* K :=
  (MvPolynomial.aeval (R := g.Eb) a).toRingHom.comp (MvPolynomial.map g.vE.integer.subtype)

theorem evalInteger_apply {m : ℕ} (a : Fin m → K) (Q : MvPolynomial (Fin m) g.vE.integer) :
    evalInteger g a Q = MvPolynomial.aeval a (MvPolynomial.map g.vE.integer.subtype Q) := rfl

end Desingularization.SemistableReduction.LevelIdeals.VertexValuationsFinite
