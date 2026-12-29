module
public import ThreeBlock

@[expose] public section
namespace Twelve.Three
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem edgeChecked0 : Span edgeOK 0 192 := edgeSpan 0 192 (by decide +kernel)

private theorem edgeChecked192 : Span edgeOK 192 384 := edgeSpan 192 192 (by decide +kernel)

private theorem edgeChecked384 : Span edgeOK 384 576 := edgeSpan 384 192 (by decide +kernel)

private theorem edgeChecked576 : Span edgeOK 576 768 := edgeSpan 576 192 (by decide +kernel)

private theorem edgeChecked768 : Span edgeOK 768 960 := edgeSpan 768 192 (by decide +kernel)

private theorem edgeChecked960 : Span edgeOK 960 1152 := edgeSpan 960 192 (by decide +kernel)

private theorem edgeChecked1152 : Span edgeOK 1152 1344 := edgeSpan 1152 192 (by decide +kernel)

private theorem edgeChecked1344 : Span edgeOK 1344 1536 := edgeSpan 1344 192 (by decide +kernel)

private theorem edgeChecked1536 : Span edgeOK 1536 1728 := edgeSpan 1536 192 (by decide +kernel)

private theorem edgeChecked1728 : Span edgeOK 1728 1920 := edgeSpan 1728 192 (by decide +kernel)

private theorem edgeChecked1920 : Span edgeOK 1920 2112 := edgeSpan 1920 192 (by decide +kernel)

private theorem edgeChecked2112 : Span edgeOK 2112 2304 := edgeSpan 2112 192 (by decide +kernel)

private theorem edgeChecked2304 : Span edgeOK 2304 2496 := edgeSpan 2304 192 (by decide +kernel)

private theorem edgeChecked2496 : Span edgeOK 2496 2688 := edgeSpan 2496 192 (by decide +kernel)

private theorem edgeChecked2688 : Span edgeOK 2688 2880 := edgeSpan 2688 192 (by decide +kernel)

private theorem edgeChecked2880 : Span edgeOK 2880 3072 := edgeSpan 2880 192 (by decide +kernel)

private theorem edgeChecked3072 : Span edgeOK 3072 3264 := edgeSpan 3072 192 (by decide +kernel)

private theorem edgeChecked3264 : Span edgeOK 3264 3456 := edgeSpan 3264 192 (by decide +kernel)

private theorem edgeChecked3456 : Span edgeOK 3456 3648 := edgeSpan 3456 192 (by decide +kernel)

private theorem edgeChecked3648 : Span edgeOK 3648 3840 := edgeSpan 3648 192 (by decide +kernel)

private theorem edgeChecked3840 : Span edgeOK 3840 4032 := edgeSpan 3840 192 (by decide +kernel)

private theorem edgeChecked4032 : Span edgeOK 4032 4224 := edgeSpan 4032 192 (by decide +kernel)

private theorem edgeChecked4224 : Span edgeOK 4224 4416 := edgeSpan 4224 192 (by decide +kernel)

private theorem edgeChecked4416 : Span edgeOK 4416 4608 := edgeSpan 4416 192 (by decide +kernel)

private theorem edgeChecked4608 : Span edgeOK 4608 4800 := edgeSpan 4608 192 (by decide +kernel)

private theorem edgeChecked4800 : Span edgeOK 4800 4992 := edgeSpan 4800 192 (by decide +kernel)

private theorem edgeChecked4992 : Span edgeOK 4992 5184 := edgeSpan 4992 192 (by decide +kernel)

private theorem edgeChecked5184 : Span edgeOK 5184 5376 := edgeSpan 5184 192 (by decide +kernel)

private theorem edgeChecked5376 : Span edgeOK 5376 5568 := edgeSpan 5376 192 (by decide +kernel)

private theorem edgeChecked5568 : Span edgeOK 5568 5760 := edgeSpan 5568 192 (by decide +kernel)

private theorem edgeChecked5760 : Span edgeOK 5760 5952 := edgeSpan 5760 192 (by decide +kernel)

private theorem edgeChecked5952 : Span edgeOK 5952 6144 := edgeSpan 5952 192 (by decide +kernel)

private theorem edgeChecked6144 : Span edgeOK 6144 6336 := edgeSpan 6144 192 (by decide +kernel)

private theorem edgeChecked6336 : Span edgeOK 6336 6528 := edgeSpan 6336 192 (by decide +kernel)

private theorem edgeChecked6528 : Span edgeOK 6528 6720 := edgeSpan 6528 192 (by decide +kernel)

private theorem edgeChecked6720 : Span edgeOK 6720 6912 := edgeSpan 6720 192 (by decide +kernel)

private theorem edgeChecked6912 : Span edgeOK 6912 7104 := edgeSpan 6912 192 (by decide +kernel)

private theorem edgeChecked7104 : Span edgeOK 7104 7296 := edgeSpan 7104 192 (by decide +kernel)

private theorem edgeChecked7296 : Span edgeOK 7296 7488 := edgeSpan 7296 192 (by decide +kernel)

private theorem edgeChecked7488 : Span edgeOK 7488 7680 := edgeSpan 7488 192 (by decide +kernel)

private theorem edgeChecked7680 : Span edgeOK 7680 7872 := edgeSpan 7680 192 (by decide +kernel)

private theorem edgeChecked7872 : Span edgeOK 7872 8064 := edgeSpan 7872 192 (by decide +kernel)

private theorem edgeChecked8064 : Span edgeOK 8064 8256 := edgeSpan 8064 192 (by decide +kernel)

private theorem edgeChecked8256 : Span edgeOK 8256 8448 := edgeSpan 8256 192 (by decide +kernel)

private theorem edgeChecked8448 : Span edgeOK 8448 8640 := edgeSpan 8448 192 (by decide +kernel)

private theorem edgeChecked8640 : Span edgeOK 8640 8832 := edgeSpan 8640 192 (by decide +kernel)

private theorem edgeChecked8832 : Span edgeOK 8832 9024 := edgeSpan 8832 192 (by decide +kernel)

private theorem edgeChecked9024 : Span edgeOK 9024 9216 := edgeSpan 9024 192 (by decide +kernel)

private theorem edgeChecked9216 : Span edgeOK 9216 9408 := edgeSpan 9216 192 (by decide +kernel)

private theorem edgeChecked9408 : Span edgeOK 9408 9600 := edgeSpan 9408 192 (by decide +kernel)

private theorem edgeChecked9600 : Span edgeOK 9600 9618 := edgeSpan 9600 18 (by decide +kernel)

theorem edgeChecked : Span edgeOK 0 9618 :=
  (combine (combine (combine (combine (combine edgeChecked0 (combine edgeChecked192 edgeChecked384)) (combine edgeChecked576 (combine edgeChecked768 edgeChecked960))) (combine (combine edgeChecked1152 (combine edgeChecked1344 edgeChecked1536)) (combine edgeChecked1728 (combine edgeChecked1920 edgeChecked2112)))) (combine (combine (combine edgeChecked2304 (combine edgeChecked2496 edgeChecked2688)) (combine edgeChecked2880 (combine edgeChecked3072 edgeChecked3264))) (combine (combine edgeChecked3456 (combine edgeChecked3648 edgeChecked3840)) (combine (combine edgeChecked4032 edgeChecked4224) (combine edgeChecked4416 edgeChecked4608))))) (combine (combine (combine (combine edgeChecked4800 (combine edgeChecked4992 edgeChecked5184)) (combine edgeChecked5376 (combine edgeChecked5568 edgeChecked5760))) (combine (combine edgeChecked5952 (combine edgeChecked6144 edgeChecked6336)) (combine (combine edgeChecked6528 edgeChecked6720) (combine edgeChecked6912 edgeChecked7104)))) (combine (combine (combine edgeChecked7296 (combine edgeChecked7488 edgeChecked7680)) (combine edgeChecked7872 (combine edgeChecked8064 edgeChecked8256))) (combine (combine edgeChecked8448 (combine edgeChecked8640 edgeChecked8832)) (combine (combine edgeChecked9024 edgeChecked9216) (combine edgeChecked9408 edgeChecked9600))))))
