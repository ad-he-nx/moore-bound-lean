module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk120 : stripCertificateChunkCheck30 2 stripCertificate2 30720 = true := by
  decide +kernel

theorem stripCertificate2_chunk121 : stripCertificateChunkCheck30 2 stripCertificate2 30976 = true := by
  decide +kernel

theorem stripCertificate2_chunk122 : stripCertificateChunkCheck30 2 stripCertificate2 31232 = true := by
  decide +kernel

theorem stripCertificate2_chunk123 : stripCertificateChunkCheck30 2 stripCertificate2 31488 = true := by
  decide +kernel

theorem stripCertificate2_chunk124 : stripCertificateChunkCheck30 2 stripCertificate2 31744 = true := by
  decide +kernel

theorem stripCertificate2_chunk125 : stripCertificateChunkCheck30 2 stripCertificate2 32000 = true := by
  decide +kernel

theorem stripCertificate2_chunk126 : stripCertificateChunkCheck30 2 stripCertificate2 32256 = true := by
  decide +kernel

theorem stripCertificate2_chunk127 : stripCertificateChunkCheck30 2 stripCertificate2 32512 = true := by
  decide +kernel

end HalvingLines
