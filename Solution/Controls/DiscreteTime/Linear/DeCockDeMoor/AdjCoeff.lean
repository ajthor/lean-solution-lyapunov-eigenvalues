module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.MatrixPolynomialAlgebra

/-!
# Coefficients of the adjugate of `X - M`

The adjugate of the characteristic matrix `X - M` is a matrix of polynomials of degree less than
the dimension. Its coefficient matrices `adjCoeff M j` satisfy
`adj (X - M) = ∑ j, X ^ j • adjCoeff M j`.
-/

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `adjCoeff M j` is the matrix of coefficients of `X ^ j` in the entries of `adj (X - M)`. It is
notation for Mathlib's `(matPolyEquiv (charmatrix M).adjugate).coeff j`. -/
scoped macro "adjCoeff " M:term:max j:term:max : term =>
  `((matPolyEquiv (Matrix.charmatrix $M).adjugate).coeff $j)

end Matrix
